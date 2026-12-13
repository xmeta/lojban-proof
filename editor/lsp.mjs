// Stdio LSP server with full document sync and pull diagnostics.
import {Worker} from 'node:worker_threads';
import {TextDecoder} from 'node:util';

const docs = new Map();
let encoding = 'utf-16', shutdown = false;
function send(body) {
  const data = Buffer.from(JSON.stringify({jsonrpc:'2.0',...body}));
  process.stdout.write('Content-Length: ' + data.length + '\r\n\r\n');
  process.stdout.write(data);
}
const fail = (id,code,message) => send({id,error:{code,message}});

function stop(doc, code=-32801, message='Content modified') {
  if (doc.pending !== undefined) fail(doc.pending,code,message);
  doc.pending = undefined;
  doc.worker?.terminate();
  doc.worker = undefined;
}

function pull(doc,id) {
  if (doc.pending !== undefined) stop(doc);
  doc.pending = id;
  if (!doc.worker) {
    const worker = new Worker(new URL('./worker.mjs',import.meta.url));
    doc.worker = worker;
    worker.on('message', result => {
      if (doc.worker !== worker || doc.pending === undefined) return;
      const id = doc.pending;
      doc.pending = undefined;
      if (result.error) fail(id,-32603,result.error);
      else send({id,result});
    });
    worker.on('error', e => {
      if (doc.worker === worker) stop(doc,-32603,e.message);
    });
  }
  doc.worker.postMessage({source:doc.source,encoding});
}

function handle({id,method,params}) {
  const td = params?.textDocument;
  const doc = docs.get(td?.uri);
  if (method === 'exit') process.exit(shutdown ? 0 : 1);
  if (shutdown) {
    if (id !== undefined) fail(id,-32600,'Already shut down');
    return;
  }
  switch(method) {
    case 'initialize': {
      const offered = params?.capabilities?.general?.positionEncodings;
      if (Array.isArray(offered) && offered.includes('utf-8')) encoding = 'utf-8';
      send({id,result:{capabilities:{positionEncoding:encoding, textDocumentSync:1,
        diagnosticProvider:{interFileDependencies:false,workspaceDiagnostics:false}}}});
      break;
    }
    case 'shutdown':
      shutdown = true;
      for (const d of docs.values()) stop(d);
      send({id,result:null});
      break;
    case 'textDocument/didOpen':
      if (doc) stop(doc);
      docs.delete(td.uri);
      if (docs.size < 16 && typeof td.text === 'string' && Number.isInteger(td.version))
        docs.set(td.uri,{source:td.text,version:td.version});
      break;
    case 'textDocument/didChange': {
      if (!doc || td.version <= doc.version) break;
      if (doc.pending !== undefined) stop(doc);
      const changes = params.contentChanges;
      if (!Number.isInteger(td.version) || changes?.length !== 1 ||
          changes[0]?.range != null || typeof changes[0]?.text !== 'string') {
        stop(doc);
        docs.delete(td.uri);
        break;
      }
      doc.source = changes[0].text;
      doc.version = td.version;
      break;
    }
    case 'textDocument/didClose':
      if (doc) stop(doc);
      docs.delete(td.uri);
      break;
    case 'textDocument/diagnostic':
      if (!doc) fail(id,-32602,'Open a full document first');
      else pull(doc,id);
      break;
    case '$/cancelRequest':
      for (const d of docs.values())
        if (d.pending !== undefined && d.pending === params.id) stop(d,-32800,'Request cancelled');
      break;
    default:
      if (id !== undefined) fail(id,-32601,'Unknown method');
  }
}

let input = Buffer.alloc(0);
process.stdin.on('data', chunk => {
  input = Buffer.concat([input,chunk]);
  for (;;) {
    const end = input.indexOf('\r\n\r\n');
    if (end < 0 && input.length <= 8192) return;
    if (end < 0 || end > 8192) process.exit(2);
    const header = input.subarray(0,end).toString('ascii');
    const match = /^Content-Length: *(\d+)\r?$/im.exec(header);
    if (!match || Number(match[1]) > 1048576) process.exit(2);
    const next = end + 4 + Number(match[1]);
    if (input.length < next) return;
    let message;
    try {
      const body = new TextDecoder('utf-8',{fatal:true}).decode(input.subarray(end+4,next));
      message = JSON.parse(body);
    } catch { fail(null,-32700,'Invalid message'); }
    // A body that is valid JSON but not a request object is an invalid request.
    if (message !== undefined && (typeof message !== 'object' || message === null ||
        Array.isArray(message))) {
      fail(null,-32600,'Invalid request');
      message = undefined;
    }
    // A failure while handling a request answers that request, not a parse error.
    if (message !== undefined) {
      try { handle(message); } catch (e) {
        if (message.id !== undefined) fail(message.id,-32603,'Internal error');
      }
    }
    input = input.subarray(next);
  }
});
process.stdin.on('end', () => process.exit(shutdown ? 0 : 1));
