import {parentPort} from 'node:worker_threads';
import {readFileSync} from 'node:fs';
import {Document, wasmChecker} from './document.mjs';

const path = new URL('../target/editor.wasm', import.meta.url);
const {instance} = await WebAssembly.instantiate(readFileSync(path));
const document = new Document(wasmChecker(instance.exports));
parentPort.on('message', ({source, encoding}) => {
  try {
    const result = document.update(source);
    const lines = source.split(/\r\n|\r|\n/);
    const items = result.diagnostics.map(({line,start,end,message}) => ({
      range:{start:{line,character:start},
             end:{line,character: encoding === 'utf-8' || !end ? end : lines[line].length}},
      severity:1, source:'lojban-proof', message
    }));
    parentPort.postMessage({kind:'full',items});
  } catch (e) {
    parentPort.postMessage({error:e.message});
  }
});
