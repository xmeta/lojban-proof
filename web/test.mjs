import fs from 'node:fs';
import assert from 'node:assert/strict';
const site=process.argv[2]??'site';
const {engine}=await import('../target/'+site+'/engine.js');
const run = engine(...['peg','proof'].map(n=> {
  const mod = new WebAssembly.Module(fs.readFileSync('target/'+site+'/'+n+'.wasm'));
  assert.deepEqual(WebAssembly.Module.imports(mod),[]);
  return new WebAssembly.Instance(mod).exports;
}));
// LPFLP001: magic, source length, core length, exact source, LPCORE01.
// Structure and determinism only; the native checker rechecks the proof.
function envelope(source,c){
  const view=new DataView(c.buffer,c.byteOffset,c.byteLength);
  const bytes=new TextEncoder().encode(source);
  assert.equal(new TextDecoder().decode(c.subarray(0,8)),'LPFLP001',source);
  assert.equal(view.getUint32(8,true),bytes.length,source);
  assert.equal(c.length,16+bytes.length+view.getUint32(12,true),source);
  assert.deepEqual(c.subarray(16,16+bytes.length),bytes,source);
  assert.equal(new TextDecoder().decode(c.subarray(16+bytes.length,24+bytes.length)),'LPCORE01',source);
  assert.deepEqual(run('auto',source).certificate,c,'deterministic certificate: '+source);
}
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
    envelope(source,result.certificate);
  } else {
    assert.equal(result.lean,undefined);
    assert.equal(result.certificate,undefined);
  }
}
assert.deepEqual(run('auto',imp(p,q)).model,[true,false,false]);
assert.deepEqual(run('auto',imp(r,imp(q,p))).model,[false,true,true]);
assert.deepEqual(run('auto',r).model,[false,false,false]);
assert.equal(run('manual','id : P -> P := intro h0; exact h0').status,0);
assert.equal(run('manual','id : P -> Q := intro h0; exact h0').status,8);
console.log(run('auto',imp(p,p)));

// All ordered trees with up to three implications. Evaluate directly from
// the generator, independently of the parser, lowering and Wasm checker.
const levels=[[p,q,r].map((source,i)=>({source,evalAt:m=>m[i]}))];
for(let size=1;size<=3;size++){
  const next=[];
  for(let i=0;i<size;i++){
    for(const a of levels[i]) for(const b of levels[size-1-i]){
      next.push({source:imp(a.source,b.source),evalAt:m=>!a.evalAt(m)||b.evalAt(m)});
    }
  }
  levels.push(next);
}
const assignments=Array.from({length:8},(_,k)=>[1,2,4].map(bit=>!!(k&bit)));
const counts={};
assert.equal(levels.flat().length,471);
for(const {source,evalAt} of levels.flat()){
  const {status,model,lean,certificate}=run('auto',source);
  assert.equal(status===0,certificate!==undefined,source);
  if(status===0) envelope(source,certificate);
  counts[status]=(counts[status]??0)+1;
  if(assignments.every(evalAt)){
    // Classical validity alone cannot establish constructive provability.
    assert.ok([0,1,4].includes(status),source);
    assert.equal(model,undefined);
  }else{
    assert.equal(status,9,source);
    assert.equal(evalAt(model),false,source);
    assert.equal(lean,undefined);
  }
}
console.log('471 FLP-0 formulas by status',counts);
assert.equal(counts[4]??0,0,'no search cutoffs in the 471-formula corpus');
