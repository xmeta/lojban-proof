// Shared by the offline language server and the native/Wasm comparison.
const bytes = new TextEncoder();
function requireThat(ok, message) {
  if (!ok) throw new Error(message);
}

function proposition(text) {
  const tokens = text.match(/->|[PQR()]|[^\s]/gu) ?? [];
  let i = 0;
  function parse(depth) {
    requireThat(depth < 64, 'formula depth limit');
    const token = tokens[i++];
    let left;
    if (token === '(') {
      left = parse(depth + 1);
      requireThat(tokens[i++] === ')', 'expected )');
    } else {
      requireThat(['P','Q','R'].includes(token), 'expected P, Q or R');
      left = token;
    }
    if (tokens[i] !== '->') return left;
    i++;
    return [left, parse(depth + 1)];
  }
  const goal = parse(0);
  requireThat(i === tokens.length, 'trailing tokens');
  return goal;
}

function compile(text, context) {
  const match = /^([^:]+):=([^:]+)$/u.exec(text);
  requireThat(match, 'expected proposition := tactics');
  const goal = proposition(match[1]);
  const steps = match[2].split(';').map(step => step.trim());
  requireThat(steps.length <= 96, 'tactic limit');
  const locals = [];
  const dependencies = new Map();
  let cursor = 0;
  function solve(ty) {
    const step = steps[cursor++];
    requireThat(step, 'open goal: ' + JSON.stringify(ty));
    const parts = /^(intro|apply|exact) +([a-z][a-z0-9_]*)$/u.exec(step);
    requireThat(parts, 'invalid tactic: ' + step);
    const [, op, name] = parts;
    if (op === 'intro') {
      requireThat(/^h([0-9]|1[0-5])$/.test(name), 'expected h0 through h15');
      requireThat(Array.isArray(ty), 'intro requires implication');
      locals.unshift({name, ty:ty[0]});
      const body = solve(ty[1]);
      locals.shift();
      return {ty, op:3, body};
    }
    const index = locals.findIndex(x => x.name === name);
    let term;
    if (index >= 0) {
      term = {ty:locals[index].ty, op:2, index};
    } else {
      const ref = context.get(name);
      requireThat(ref, 'unknown or rejected declaration: ' + name);
      dependencies.set(name, ref);
      term = ref.term;
    }
    if (op === 'exact') return term;
    requireThat(Array.isArray(term.ty), 'apply requires implication');
    return {ty, op:4, fn:term, arg:solve(term.ty[0])};
  }
  const term = solve(goal);
  requireThat(cursor === steps.length, 'unused tactics');
  return {term, goal, dependencies};
}

// Reconstruct a complete certificate including shared closed lemmas.
// Only the kernel may decide if its actual type equals the declared goal.
function certificate(entry) {
  const types = new Map(), terms = new Map(), rows = [];
  function type(t) {
    if (!types.has(t)) {
      const row = Array.isArray(t) ? [1,type(t[0]),type(t[1]),0] : [0,'PQR'.indexOf(t),0,0];
      requireThat(types.size < 4096, 'type limit');
      rows.push(row);
      types.set(t,types.size);
    }
    return types.get(t);
  }
  function emit(t, depth) {
    if (terms.has(t)) return terms.get(t);
    requireThat(depth < 128, 'proof depth limit');
    const a = t.op === 2 ? t.index : emit(t.body ?? t.fn, depth+1);
    const b = t.op === 4 ? emit(t.arg, depth+1) : 0;
    requireThat(terms.size < 4096, 'term limit');
    rows.push([t.op,type(t.ty),a,b]);
    terms.set(t,terms.size);
    return terms.get(t);
  }
  const goal = type(entry.goal);
  const root = emit(entry.term,0);
  return {rows,goal,root};
}

export function wasmChecker(wasm) {
  return ({rows,goal,root}) => {
    wasm.reset();
    for (const row of rows) wasm.push(...row);
    return wasm.finish(goal,root);
  };
}

export class Document {
  #cache = new Map();
  #scope;
  #check;
  constructor(check) { this.#check = check; }

  update(source, {environment='', version='core-v1', axioms=[], cancelled=()=>false}={}) {
    requireThat(typeof environment === 'string' && typeof version === 'string'
      && Array.isArray(axioms) && axioms.every(x=>typeof x === 'string'), 'invalid context');
    // Axioms are never trusted. Changes still invalidate the whole environment.
    const scope = JSON.stringify([environment,version,axioms]);
    const previous = scope === this.#scope ? this.#cache : new Map();
    const next = new Map(), seen = new Set(), diagnostics = [];
    let checked = 0, reused = 0;
    const lines = source.length <= 65536 ? source.split(/\r?\n/) : [];
    if (!lines.length || lines.length > 512 || bytes.encode(source).length > 65536) {
      if (cancelled()) return null;
      this.#cache = new Map();
      this.#scope = undefined;
      return {verified:[], diagnostics:[{line:0,start:0,end:0,message:'document limit'}],
              checked:0,reused:0};
    }
    for (const [line, raw] of lines.entries()) {
      if (cancelled()) return null;
      if (!raw.trim() || raw.trimStart().startsWith('#')) continue;
      try {
        requireThat(raw.length <= 2048, 'line limit');
        const decl = /^ *([a-z][a-z0-9_]*) *:(.*)$/u.exec(raw);
        requireThat(decl && !/^h\d+$/.test(decl[1]), 'expected declaration name and colon');
        const [, name, body] = decl;
        requireThat(!seen.has(name), 'duplicate declaration: ' + name);
        seen.add(name);
        const old = previous.get(name);
        if (old?.raw === raw && [...old.dependencies].every(([n,ref]) => next.get(n) === ref)) {
          next.set(name,old);
          reused++;
          continue;
        }
        const entry = compile(body,next);
        checked++;
        const status = this.#check(certificate(entry));
        requireThat(status === 0, status === 2 ? 'kernel limit' : 'kernel rejected proof');
        next.set(name,{...entry,raw});
      } catch (error) {
        diagnostics.push({line, start:0, end:bytes.encode(raw).length, message:error.message});
      }
    }
    if (cancelled()) return null;
    this.#cache = next;
    this.#scope = scope;
    return {verified:[...next.keys()], diagnostics, checked, reused};
  }
}
