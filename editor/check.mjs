import {readFileSync} from 'node:fs';
import {Document,wasmChecker} from './document.mjs';

if (process.argv.length !== 3) {
  console.error('Usage: node editor/check.mjs FILE');
  process.exit(2);
}
try {
  const file = readFileSync(process.argv[2]);
  const source = new TextDecoder('utf-8',{fatal:true}).decode(file);
  const {instance} = await WebAssembly.instantiate(readFileSync(new URL('../target/editor.wasm', import.meta.url)));
  const result = new Document(wasmChecker(instance.exports)).update(source);
  console.log(JSON.stringify(result));
  if (result.diagnostics.length || !result.verified.length) process.exitCode = 1;
} catch (e) {
  console.error(e.message);
  process.exitCode = 2;
}
