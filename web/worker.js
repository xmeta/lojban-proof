import {engine} from './engine.js';

async function load(name) {
  const response = await fetch(new URL(name, import.meta.url));
  if (!response.ok) throw Error(name);
  const {instance} = await WebAssembly.instantiate(await response.arrayBuffer());
  return instance.exports;
}

try {
  const run = engine(...await Promise.all(['peg.wasm','proof.wasm'].map(load)));
  self.onmessage = ({data}) => {
    const start = performance.now();
    const result = run(data.mode, data.source);
    self.postMessage({...result, ms:performance.now()-start});
  };
  self.postMessage({ready:true});
} catch {
  self.postMessage({failed:true});
}
