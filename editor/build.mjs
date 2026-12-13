import {execFileSync} from 'node:child_process';
import {resolve} from 'node:path';

const target = resolve('target');
const triple = 'wasm32-unknown-unknown';
function run(bin, ...args) {
  execFileSync(bin, args, {stdio:'inherit'});
}
for (const args of [[], ['--target', triple]]) {
  run('cargo', 'build', '--target-dir', target, '--locked', '--offline', '--release',
      ...args, ...(args.length ? ['--lib'] : ['--example', 'editor_kernel']));
}
run('rustc', '--edition=2021', '--target', triple, '--crate-type=cdylib',
    '-Dwarnings', '-Copt-level=s', '--extern',
    'lojban_proof=' + resolve(target,triple,'release/liblojban_proof.rlib'),
    'examples/editor_kernel.rs', '-o', resolve(target,'editor.wasm'));
