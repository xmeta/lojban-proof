# Browser proof playground

[Open the demo](https://xmeta.github.io/lojban-proof/)

The module worker loads two local Wasm modules. The unmodified parser
produces raw AST event pairs for the Rust FLP profile. The proof module
uses the pinned parser rule-name table and the existing bounded search,
goal comparison and Rust kernel. Lean source is an export only. Manual
mode uses the same offline editor and kernel as the stdio language server.

## Build and check

Use Python 3, Node 24, Rust and a clean checkout of the revision below.
Run these commands at the repository root.

```sh
git clone -c core.autocrlf=false --no-checkout https://github.com/xmeta/lojban_peg_rs.git target/peg
git -C target/peg checkout --detach bf8760c5fbc25a64a760a59f2cd082e447a7d455
rustup target add wasm32-unknown-unknown
python3 web/build.py target/peg
node web/test.mjs
python3 -m http.server 8175 --bind 127.0.0.1 --directory target/site
```

In another terminal with Python Playwright and Chromium installed, run
`python3 web/browser_test.py http://127.0.0.1:8175/`. The same test accepts
the deployed URL. All URLs are relative to support a Pages project path.
Use HTTP or HTTPS, since module workers cannot run from file URLs.

GitHub Pages serves the root of the gh-pages branch. Publish only the
contents of a clean target/site build, including .nojekyll, license.txt,
peg-license.txt and notices.txt. The CI workflow tests changes without
granting PRs deployment rights. Publication is separate from merging.
