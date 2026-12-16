import {readFileSync} from 'node:fs';
import {Document,wasmChecker} from './document.mjs';

const shared = process.argv[2] === '--shared';
if (process.argv.length !== (shared ? 4 : 3)) {
  console.error('Usage: node editor/check.mjs [--shared] FILE');
  process.exit(2);
}
try {
  const file = readFileSync(process.argv.at(-1));
  const source = new TextDecoder('utf-8',{fatal:true}).decode(file);
  const {instance} = await WebAssembly.instantiate(readFileSync(new URL('../target/editor.wasm', import.meta.url)));
  const result = new Document(wasmChecker(instance.exports,{shared})).update(source);
  if (shared) result.kernel = 'm0+shared-pi';
  console.log(JSON.stringify(result));
  if (result.diagnostics.length || !result.verified.length) process.exitCode = 1;
} catch (e) {
  console.error(e.message);
  process.exitCode = 2;
}
