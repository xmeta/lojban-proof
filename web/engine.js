import {Document, wasmChecker} from './document.js';

export function engine(peg, core) {
  const editor = new Document(wasmChecker(core));
  return (mode, source) => {
    if (mode === 'manual') {
      const {verified, diagnostics} = editor.update(source);
      return {verified, diagnostics, status: diagnostics.length || !verified.length ? 8 : 0};
    }
    const bytes = new TextEncoder().encode(source);
    if (bytes.length > 4096 || bytes.length > peg.input_cap()) return {status:4};
    new Uint8Array(peg.memory.buffer, peg.input_ptr(), bytes.length).set(bytes);
    const end = peg.parse_ast(bytes.length, 0);
    core.begin();
    for (const b of bytes) core.byte(b);
    const pairs = new Uint32Array(peg.memory.buffer, peg.ast_ptr(), peg.ast_len());
    if (pairs.length % 2) return {status:5};
    for (let i=0; i<pairs.length; i+=2) core.event(pairs[i], pairs[i+1]);
    const status = core.prove(end, peg.parse_error(), peg.ast_truncated());
    const output = new TextDecoder('utf-8',{fatal:true}).decode(
      new Uint8Array(core.memory.buffer,core.result_ptr(),core.result_len()));
    const [mapping, payload] = output.split('\0');
    const nodes = mapping.trimEnd().split('\n').slice(1).map(row=>row.split('\t'));
    if (status === 9) {
      if (!/^[01]{3}$/.test(payload)) throw Error('Invalid countermodel');
      return {status, nodes, model:[...payload].map(bit=>bit==='1')};
    }
    if (status !== 0) return {status, nodes};
    // Copy the LPFLP001 envelope out of Wasm memory; the next request reuses it.
    const certificate = new Uint8Array(core.memory.buffer, core.certificate_ptr(),
      core.certificate_len()).slice();
    const magic = [...'LPFLP001'].map(c => c.charCodeAt(0));
    if (certificate.length < 16 || magic.some((c, i) => certificate[i] !== c)) {
      throw Error('Invalid certificate');
    }
    return {status, nodes, lean:payload, certificate};
  };
}
