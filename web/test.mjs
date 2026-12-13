import fs from 'node:fs';
import assert from 'node:assert/strict';
import {engine} from '../target/site/engine.js';
const run = engine(...['peg','proof'].map(n=> {
  const mod = new WebAssembly.Module(fs.readFileSync('target/site/'+n+'.wasm'));
  assert.deepEqual(WebAssembly.Module.imports(mod),[]);
  return new WebAssembly.Instance(mod).exports;
}));
const imp = (a,b)=>"lo du'u "+a+" kei cu nibli lo du'u "+b+" kei";
const p='broda', q='brode', r='brodi';
for (const [source,status] of [[imp(p,p),0],[imp(p,imp(q,p)),0],
    [imp(imp(q,r),imp(imp(p,q),imp(p,r))),0],[imp(p,q),1],['ganai broda gi broda',3],
    ["ko'a broda",3],['x'.repeat(4097),4],[imp(p,p),0]]) {
  const result=run('auto',source);
  assert.equal(result.status,status,source);
  if (status===0) {
    assert.match(result.lean,/theorem flpTheorem/);
    assert.equal(result.nodes.at(-1)[2],source);
  } else assert.equal(result.lean,undefined);
}
assert.equal(run('manual','id : P -> P := intro h0; exact h0').status,0);
assert.equal(run('manual','id : P -> Q := intro h0; exact h0').status,8);
console.log(run('auto',imp(p,p)));
