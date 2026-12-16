# Browser proof playground

[Open the demo](https://xmeta.github.io/lojban-proof/)

The module worker loads two local Wasm modules. The unmodified parser
produces raw AST event pairs for the Rust FLP profile. The proof module
uses the pinned parser rule-name table and the existing bounded search,
goal comparison and Rust kernel. Lean source is an export only. Manual
mode uses the same offline editor and kernel as the stdio language server.

Try 恒等 (identity), 反例 (counterexample) and パースの法則 (Peirce's law).
Boolean search runs first so a proof-search limit cannot hide a refutation.
Rust checks a candidate assignment against the lowered original goal before
the UI shows its relevant atoms. No Boolean counterexample leaves the
constructive question open. Limits and checker failures remain separate.
Only a checked proof enables Lean export.

## 証明書の保存と再検査 (#63)

自動証明で「証明を検証しました」と表示されたときだけ、結果欄に
「証明書を保存 (.lpf)」が出ます。保存されるのは、ブラウザ内の Rust が
検査した証明から作る [LPFLP001](../docs/proof-certificate.md) 証明書です。
原文の UTF-8 バイト列と LPCORE01 の証明項を含み、ネイティブ CLI の
`--certificate` と同じバイト列になります。保存は Blob から行い、外部へは
通信しません。反例、判定保留、上限、エラー、手動検査では保存できません。
入力の編集、モードの切り替え、再実行の後は、古い結果のボタンを押しても
保存されません。

受け取った人は、送り手とは別に意図した原文を用意し、固定版の PEG で
再検査します。証明探索も Lean も実行しません。

```sh
source="lo du'u broda kei cu nibli lo du'u broda kei"
bash experiments/flp0/run-e2e.sh /path/to/pinned/lojban_peg_rs --check-certificate "$source" < flp0-proof.lpf
# SOURCE_CERTIFICATE_VERIFIED; RUST_VERIFIED; LEAN_NOT_RUN
sha256sum flp0-proof.lpf
```

CI では、別の原文、証明項の改変、切り詰め、末尾の追加の各例が終了コード 6
(`CERTIFICATE_REJECTED`) で拒否されることを確かめています。これは試した
改変の例が拒否されることを示すもので、あらゆるバイト列の書き換えを検出する
保証ではありません。書き換え後も同じ原文の正しい証明であれば受理されます。この検査は Rust の検査器だけで
行い、`LEAN_NOT_RUN` のとおり Lean では検査していません。Lean で確認する
場合は `--verify` を別に使います。証明書は送り手を認証しません。同じ
ファイルであることを確かめるには、別経路で受け取った SHA-256 と比べます。

Browser CI saves the identity and composition certificates through real
downloads (`browser_test.py URL DIR`), then `web/check_certificates.sh`
rechecks them in a separate native process, compares them with the native
export and rejects truncation, a flipped proof byte, trailing data, a
swapped source and a forged source header.

## Build and check

Use Python 3, Node 24, pinned Rust 1.100.1 and a clean checkout of the revision below.
Run these commands at the repository root.

```sh
git clone -c core.autocrlf=false --no-checkout https://github.com/xmeta/lojban_peg_rs.git target/peg
git -C target/peg checkout --detach bf8760c5fbc25a64a760a59f2cd082e447a7d455
rustup toolchain install 1.100.1 --profile minimal --component rustfmt --component clippy
rustup target add --toolchain 1.100.1 wasm32-unknown-unknown
rustup run 1.100.1 python3 web/build.py target/peg
node web/test.mjs
python3 -m http.server 8175 --bind 127.0.0.1 --directory target/site
```

In another terminal with Python Playwright and Chromium installed, run
`python3 web/browser_test.py http://127.0.0.1:8175/`. The same test accepts
the deployed URL. All URLs are relative to support a Pages project path.
Use HTTP or HTTPS, since module workers cannot run from file URLs.

## Build integrity and publication

Build from a clean committed source checkout. The builder refuses to reuse
an existing output directory or compilation cache; it never removes user
files. To repeat the build, use `--output site-repeat` (or another unused
`site-<suffix>`). Both builds must have identical files and manifests for the
same source, fixed parser and toolchain/environment. This checks repeatability
in one environment, not cross-toolchain reproducibility. The manifest includes
the source and parser revisions, Rust/Cargo/Node/Python/platform metadata and
SHA-256 for every allowed file, including the licenses and complete notices.

```sh
revision=$(git rev-parse HEAD)
python3 web/artifact.py target/site --source "$revision"
python3 web/test_artifact.py target/site
rustup run 1.100.1 python3 web/build.py target/peg --output site-repeat
python3 web/artifact.py target/site --source "$revision" --against target/site-repeat
```

The read-only Browser proof demo CI tests the exact source commit, builds
twice in fresh directories, tests mutated artifacts and the real browser
(including fault injection), then uploads `browser-site-<source SHA>` with
the manifest and hidden deployment marker. A manifest alone does not prove
provenance: select the artifact from a successful, independently reviewed
exact-HEAD run, and verify the source SHA before publication. Publication
requires a separately authorized xmeta operation; the PR workflow cannot
write to gh-pages. Do not publish or claim a release on a failed comparison.

After publishing the verified artifact to the gh-pages branch, independently
check the exact deployed branch commit and served bytes. For example, with
the trusted CI artifact extracted into `target/trusted-site` and GitHub's
successful Pages deployment tied to the observed `PAGES_SHA`:

```sh
git fetch origin gh-pages
mkdir target/pages-archive
git archive "$PAGES_SHA" | tar -x -C target/pages-archive
python3 web/verify_pages.py target/trusted-site target/pages-archive --source "$revision"
```

This checks the entire branch allowlist, including `.nojekyll`, and the
public HTTPS response bodies for every served file (including both Wasm
modules and the manifest). The `.nojekyll` deployment marker is checked in
the archive only. A missing or different public file is a failure, not a
successful deployment. `browser_test.py` may also be run against the public
URL. Source integration, successful build and public release are distinct.
