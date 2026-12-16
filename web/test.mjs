import fs from 'node:fs';
import assert from 'node:assert/strict';
const site=process.argv[2]??'site';
const {engine}=await import('../target/'+site+'/engine.js');
const run = engine(...['peg','proof'].map(n=> {
  const mod = new WebAssembly.Module(fs.readFileSync('target/'+site+'/'+n+'.wasm'));
  assert.deepEqual(WebAssembly.Module.imports(mod),[]);
  return new WebAssembly.Instance(mod).exports;
}));
const imp = (a,b)=>"lo du'u "+a+" kei cu nibli lo du'u "+b+" kei";
const p='broda', q='brode', r='brodi';
for (const [source,status] of [[imp(p,p),0],[imp(p,imp(q,p)),0],
    [imp(imp(q,r),imp(imp(p,q),imp(p,r))),0],[imp(p,q),9],
    [imp(imp(imp(p,q),p),p),1],['ganai broda gi broda',3],
    ["ko'a broda",3],['x'.repeat(4097),4],[imp(p,p),0]]) {
  const result=run('auto',source);
  assert.equal(result.status,status,source);
  if(status!==9) assert.equal(result.model,undefined);
  if (status===0) {
    assert.match(result.lean,/theorem flpTheorem/);
    assert.equal(result.nodes.at(-1)[2],source);
  } else assert.equal(result.lean,undefined);
}
assert.deepEqual(run('auto',imp(p,q)).model,[true,false,false]);
assert.deepEqual(run('auto',imp(r,imp(q,p))).model,[false,true,true]);
assert.deepEqual(run('auto',r).model,[false,false,false]);
assert.equal(run('manual','id : P -> P := intro h0; exact h0').status,0);
assert.equal(run('manual','id : P -> Q := intro h0; exact h0').status,8);
console.log(run('auto',imp(p,p)));
