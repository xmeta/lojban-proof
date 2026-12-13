# Third-party notices

This file is distributed with lojban_peg_rs source, the crate package, CLI
archives and Wasm release assets, and is embedded verbatim in the standalone
Playground HTML. It records the provenance of third-party material and
reproduces the notices that its licenses require. Each verbatim license block
is checked against its upstream git blob id by scripts/test_notices.py.

## ilmentufa / camxes.js grammar

- Used in: `grammar/lojban.peg` (the single normative grammar) and the Rust
  parser code generated from it under `src/`.
- Upstream: https://github.com/lojban/ilmentufa
- Revision checked: `778ea138f7d150121ca722db7536ce3b123943ac` (2026-01-10)
- Upstream file: `camxes.peg`, blob `be2c971af4b2a2455b2a7ca4825f2ccb08501f58`
  (last changed in upstream commit `2534c3b5319f441934f27688995b3cb6aeaf4d60`).
  Its header states: "Copyright (c) 2013, 2014 Masato Hagiwara ... camxes.js can
  be used, modified, and re-distributed under MIT license."
- Upstream license file: `LICENSE`, blob `96c240a21fc4d10afe7212d1ee7dd121d5dae78e`,
  reproduced verbatim below.
- Derivation evidence: of the 462 `name <-` definitions found by a line scan of
  `grammar/lojban.peg`, 426 share a
  rule name with `camxes.peg` at the revision above and 200 have a rule body
  identical to it after whitespace normalisation. The grammar was adapted
  (renamed and added rules, Japanese comments, `*_elidable` spellings,
  morphology changes); the exact upstream revision it was first copied from is
  not recorded in this repository's history.

Upstream `LICENSE` (verbatim):

```text
The MIT License (MIT)

Copyright (c) 2014 lagleki, ilmen, and other contributors.

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.


                   ---------------------------------------


The files “camxes.js.peg” and “camxes.js” are copyright (c) 2013, 2014 Masato
Hagiwara and licensed as follow:

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in
all copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN
THE SOFTWARE.

```

## Tailwind CSS

- Used in: `web/playground.css` (generated Tailwind CSS, including Preflight),
  which `scripts/build_playground.py` embeds in the Playground HTML. Not part
  of the Rust crate, the CLI or the Wasm module.
- Upstream: https://github.com/tailwindlabs/tailwindcss, tag `v3.4.17`
  (ref `4f9f603e12b51cc53b8a09c7739b8f88c8eb87eb`); version from the banner
  `tailwindcss v3.4.17 | MIT License` in `web/playground.css`.
- Upstream license file: `LICENSE`, blob `d6a82290738a9f78946cbcb4594535d6984086dd`,
  reproduced verbatim below.

Upstream `LICENSE` (verbatim):

```text
MIT License

Copyright (c) Tailwind Labs, Inc.

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
```

## Not covered here

- The Complete Lojban Language (CLL) is cited only as a reference for rule
  behaviour and diagnostics (for example "CLL §3.6" in the playground). No CLL
  text is copied into this repository. This assessment is based on a repository
  search and is not a legal opinion.
- The rights holder of lojban_peg_rs's own code is stated in `LICENSE` as "the
  lojban_peg_rs contributors", as confirmed by the repository owner.
