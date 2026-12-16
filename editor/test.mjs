import assert from 'node:assert/strict';
import {test} from 'node:test';
import {readFileSync} from 'node:fs';
import {execFileSync, spawn} from 'node:child_process';
import {once} from 'node:events';
import {Document, wasmChecker} from './document.mjs';

const {instance,module} = await WebAssembly.instantiate(readFileSync('target/editor.wasm'));
const check = wasmChecker(instance.exports);
const first = 'id : P -> P := intro h0; exact h0';
const doc = [first, 'copy : P -> P := exact id',
  'third : P -> P := intro h0; apply copy; exact h0',
  'other : Q -> Q := intro h1; exact h1'].join('\n');
const bad = doc.replace('P -> P','P -> Q');
function observable({verified,diagnostics}) { return {verified,diagnostics}; }

test('cold and incremental edits, deletion, rebinding and cancellation', () => {
  const session = new Document(check);
  assert.equal(session.update(doc).checked,4);
  assert.equal(session.update(doc).reused,4);
  assert.equal(session.update(bad).reused,1);
  assert.deepEqual(session.update(bad).verified,['other']);
  for (const source of [doc, bad, doc.replace(first,''), doc.replaceAll('id','alt'),
    doc + '\n' + first, doc.replace('copy','moved'), doc.replace('exact id','exact third'),
    doc.replace('intro h0; exact h0','intro h2; exact h2'),doc]) {
    assert.deepEqual(observable(session.update(source)),observable(new Document(check).update(source)));
  }
  for (const large of ['#'.repeat(65537), '🙂'.repeat(20000), '\n'.repeat(512)]) {
    const over = session.update(large);
    assert.deepEqual(over.verified,[]);
    assert.equal(over.diagnostics[0].message,'document limit');
    assert.equal(session.update(doc).reused,0);
  }
  let calls=0;
  assert.equal(session.update(bad,{cancelled:()=>++calls>2}),null);
  assert.equal(session.update(doc).reused,4);
  for (const options of [{environment:'new'}, {environment:'new', version:'v2'},
      {environment:'new',version:'v2',axioms:['ignored']}]) {
    assert.equal(session.update(doc,options).checked,4);
  }
  assert.equal(session.update('x : P := exact ignored',{axioms:['ignored']}).verified.length,0);
});

test('offline Wasm matches native Rust on actual certificates and mutations', () => {
  assert.deepEqual(WebAssembly.Module.imports(module),[]);
  const cases = [];
  const d = new Document(c => { cases.push(c); return check(c); });
  for (const text of [doc,bad,'z : P -> Q := intro h0; exact h0',
      'comp : (P -> Q) -> (Q -> R) -> P -> R := intro h0; intro h1; intro h2; apply h1; apply h0; exact h2']) {
    const result = d.update(text);
    if (text.startsWith('comp')) assert.deepEqual(result.verified,['comp']);
  }
  assert.ok(cases.length >= 7);
  for (const c of [...cases]) {
    cases.push({...c, root:99999}, {...c,goal:99999});
    for (const [i,row] of c.rows.entries()) {
      const rows = c.rows.slice();
      rows[i] = [row[0],99999,99999,99999];
      cases.push({...c,rows});
    }
  }
  cases.push({rows:Array(4097).fill([0,0,0,0]),goal:0,root:0});
  const input = cases.map(c=>[...c.rows,[c.goal,c.root]].map(r=>r.join(' ')).join('\n')).join('\n')+'\n';
  const exe = 'target/release/examples/editor_kernel' + (process.platform==='win32'?'.exe':'');
  const native = execFileSync(exe,[],{input,encoding:'utf8'}).trim().split(/\s+/).map(Number);
  assert.deepEqual(native,cases.map(check));
  assert.deepEqual([...new Set(native)].sort(),[0,1,2]);
  console.log(cases.length,'native/Wasm comparisons');
});

test('raw adapter distinguishes input overflow from invalid opcodes', () => {
  const boundary = [[0,0,0,0],[1,0,0,0],...Array(4094).fill([0,0,0,0]),
    [2,0,0,0],[3,1,0,0],...Array(4094).fill([2,0,0,0])];
  const cases = [
    {rows:boundary,goal:1,root:1},
    {rows:[...boundary,[0,0,0,0]],goal:1,root:1},
    {rows:[[99,0,0,0]],goal:0,root:0},
  ];
  const input = cases.map(c=>[...c.rows,[c.goal,c.root]].map(r=>r.join(' ')).join('\n')).join('\n')+'\n';
  const exe = 'target/release/examples/editor_kernel' + (process.platform==='win32'?'.exe':'');
  assert.deepEqual(execFileSync(exe,[],{input,encoding:'utf8'}).trim().split(/\s+/).map(Number),[0,2,1]);
  assert.deepEqual(cases.map(check),[0,2,1]);
});

test('CR, LF and CRLF line breaks give the same lines', () => {
  const lf = 'a : P -> P := intro h0; exact h0\nb : P -> P := exact a\nc : Q -> P := exact a';
  const expected = observable(new Document(check).update(lf));
  assert.deepEqual(expected.verified,['a','b']);
  for (const br of ['\r\n','\r'])
    assert.deepEqual(observable(new Document(check).update(lf.replaceAll('\n',br))),expected);
});

test('open proofs and malformed declarations are not certified', () => {
  for (const line of ['x : P -> P := intro h0', 'x : P -> P := exact x',
      'x : P -> P := intro h0; exact h0; exact h0', 'x : Q := exact sorry',
      'x : P -> Q := intro h0; exact h0','日本語🙂']) {
    const result = new Document(check).update(line);
    assert.deepEqual(result.verified,[]);
    assert.equal(result.diagnostics[0].end,Buffer.byteLength(line));
  }
});

function frame(method,params,id) {
  const data=JSON.stringify({jsonrpc:'2.0',method,params,id});
  return 'Content-Length: '+Buffer.byteLength(data)+'\r\n\r\n'+data;
}

for (const encoding of ['utf-8','utf-16']) test('stdio LSP '+encoding,{timeout:15000},async t=>{
  const p=spawn(process.execPath,['editor/lsp.mjs'],{stdio:['pipe','pipe','inherit']});
  t.after(()=>p.kill());
  let bytes=Buffer.alloc(0);
  const waiting=new Map();
  function reply(id) {return new Promise(resolve=>waiting.set(id,resolve));}
  p.stdout.on('data',chunk=>{
    bytes=Buffer.concat([bytes,chunk]);
    while(bytes.includes('\r\n\r\n')) {
      const start=bytes.indexOf('\r\n\r\n')+4;
      const end=start+Number(bytes.subarray(0,start).toString().match(/Length: (\d+)/)[1]);
      if(bytes.length<end) return;
      const msg=JSON.parse(bytes.subarray(start,end));
      bytes=bytes.subarray(end);
      waiting.get(msg.id)(msg);
      waiting.delete(msg.id);
    }
  });
  const uri='file:///proof.lp';
  const pull=id=>frame('textDocument/diagnostic',{textDocument:{uri}},id);
  const change=(version,text)=>frame('textDocument/didChange',{textDocument:{uri,version},contentChanges:[{text}]});
  // A malformed notification gets no reply, so the next answer is for id 0.
  p.stdin.write(frame('textDocument/didOpen',null)+frame('textDocument/diagnostic',null,0));
  assert.equal((await reply(0)).error.code,-32602);
  // A request whose handler fails is answered by its own id.
  p.stdin.write(frame('textDocument/didClose',null,'close'));
  assert.deepEqual((await reply('close')).error,{code:-32603,message:'Internal error'});
  // A JSON body that is not an object is an invalid request with a null id.
  p.stdin.write('Content-Length: 4\r\n\r\nnull');
  assert.equal((await reply(null)).error.code,-32600);
  p.stdin.write(frame('initialize',{capabilities:{general:{positionEncodings:[encoding]}}},1));
  assert.equal((await reply(1)).result.capabilities.positionEncoding,encoding);
  const invalid='誤り🙂';
  p.stdin.write(frame('textDocument/didOpen',{textDocument:{uri,version:1,text:invalid}})+pull(2));
  const item=(await reply(2)).result.items[0];
  assert.equal(item.range.end.character,encoding==='utf-8'?Buffer.byteLength(invalid):invalid.length);
  p.stdin.write(pull(3)+frame('$/cancelRequest',{id:3}));
  assert.equal((await reply(3)).error.code,-32800);
  p.stdin.write(change(2,doc)+pull(4)+change(3,bad)+pull(5));
  const [stale,current]=await Promise.all([reply(4),reply(5)]);
  assert.equal(stale.error.code,-32801);
  assert.equal(current.result.items.length,3);
  p.stdin.write(change(2,doc)+pull(6));
  assert.equal((await reply(6)).result.items.length,3);
  p.stdin.write(change(4,doc)+pull(7));
  assert.deepEqual((await reply(7)).result.items,[]);
  p.stdin.write(frame('shutdown',null,8));
  await reply(8);
  p.stdin.write(frame('exit'));
  assert.equal((await once(p,'exit'))[0],0);
});

test('shared Pi mode rechecks proofs and never falls back to legacy acceptance', () => {
  const shared = wasmChecker(instance.exports,{shared:true});
  const session = new Document(shared);
  assert.deepEqual(session.update(doc).verified,['id','copy','third','other']);
  assert.deepEqual(session.update(bad).verified,['other']);
  assert.throws(()=>wasmChecker({finish:()=>0},{shared:true}),/unavailable/);
  const rows = [[0,73,0,0],[1,0,0,0],[2,0,0,0],[3,1,0,0]];
  assert.equal(shared({rows,goal:1,root:1}),0);
  assert.equal(shared({rows,goal:0,root:1}),1);
  const padded = rows.concat(Array.from({length:63},(_,i)=>[0,i,0,0]));
  const cert = {rows:padded,goal:1,root:1};
  assert.equal(check(cert),0);
  assert.equal(shared(cert),2);
  const output = execFileSync(process.execPath,['editor/check.mjs','--shared','editor/sample.lp']);
  assert.equal(JSON.parse(output).kernel,'m0+shared-pi');
});

test('a deep actual tactic proof stays inconclusive at the shared limit', () => {
  const source = 'deep : ' + 'P -> '.repeat(46) + 'P := ' +
    'intro h0; '.repeat(46) + 'exact h0';
  assert.deepEqual(new Document(check).update(source).verified,['deep']);
  const result = new Document(wasmChecker(instance.exports,{shared:true})).update(source);
  assert.deepEqual(result.verified,[]);
  assert.equal(result.diagnostics[0].message,'kernel limit');
});
