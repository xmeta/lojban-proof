# Fixed theorem application search comparison (#48)

Compare the already-integrated baseline and optional prefix-pruned search
on one deterministic synthetic corpus. This does not change the default,
kernel, search semantics, or supported proof fragment.

## Reproduce

From the repository root, using pinned Rust 1.100.1, Python 3 and Linux GNU
time (no external Python packages):

```sh
python3 -B bench/measure_search.py --repeats 7 --iterations 1000 --output /tmp/search-new.csv
```

Use a new output path; the driver refuses to overwrite a previous run.
Use the default Cargo target layout (or CARGO_TARGET_DIR); no custom target
triple. The runner compiles the release example offline before measurement,
runs each mode in a separate process, alternates their order by repeat,
and verifies each expected argument list or finite miss on every pass.
A limit/error or unexpected witness aborts the run. Each process warms up
once, then measures 1,000 complete passes with Rust Instant, including
search, witness construction/audit, result checks and drop, but not linking,
warmup, or subprocess startup. GNU time %M is whole-process maximum RSS
in KiB, including startup, linking and warmup; it is not allocation size
or incremental search-only memory. CI runs a one-pass smoke test of both
modes on each scenario, with no performance threshold.

## Workloads

All fixtures are project-owned synthetic definitions, not Mathlib.
Each mode receives the same goal, pool, bounds and checked library.

| Case | Cases/pass | Expected hit/miss | Description |
|---|---:|---:|---|
| direct | 1 | 1/0 | Reuse P → P without arguments |
| mixed | 32 | 10/22 | All 8 subsets of 3 candidates × 4 goals, arity ≤2 |
| large | 32 | 10/22 | Mixed plus 512 unrelated Prop postulates |
| deep | 1 | 1/0 | Four arguments, one unsuitable and one suitable candidate |
| wide-miss | 1 | 0/1 | Ten distinct node IDs with unsuitable terms, arity ≤2 |

## Observed local run, 2026-12-17 JST

- Main implementation: cb11477b82afddaa3b256080af54027a5115984f.
- AMD Ryzen 7 3700X, WSL2 Linux 6.18.58.1-microsoft-standard-WSL2,
  Rust 1.100.1 (20ddd0171 2026-11-25); 5,925 MiB guest memory,
  4,506 MiB available at setup. No core pinning or host isolation.
- Seven separate processes per mode per workload, 70 measurements total,
  1,000 passes per process. Timing is per pass, not per individual case.
- Raw measurements: [search-raw-wsl2-20261217.csv](search-raw-wsl2-20261217.csv).
- The source and raw CSV SHA-256 below identify the measured fixture
  (the Python driver subsequently normalized CSV line endings and removed a trailing blank line only).

| Scenario | Attempts baseline/pruned | Baseline µs median (min–max) | Pruned µs median (min–max) | Baseline/pruned time | Baseline RSS KiB median (min–max) | Pruned RSS KiB median (min–max) |
|---|---:|---:|---:|---:|---:|---:|
| direct | 1 / 1 | 3.258 (3.167–3.307) | 3.438 (3.346–3.487) | 0.95× | 2216 (2188–2256) | 2216 (2124–2252) |
| mixed | 127 / 110 | 208.931 (202.050–212.243) | 89.085 (86.927–92.990) | 2.35× | 2208 (2124–2224) | 2124 (2120–2216) |
| large | 127 / 110 | 1500.942 (1460.245–1545.756) | 598.002 (577.587–613.137) | 2.51× | 2480 (2388–2488) | 2476 (2392–2488) |
| deep | 31 / 9 | 41.390 (40.575–41.631) | 6.298 (6.210–6.642) | 6.57× | 2212 (2120–2240) | 2188 (2124–2224) |
| wide-miss | 111 / 11 | 130.559 (130.039–135.466) | 3.244 (3.200–3.410) | 40.24× | 2212 (2124–2228) | 2188 (2124–2228) |

The four search-heavy workloads were faster on this machine; direct
reuse was slower. RSS ranges overlap in every workload, so this is not
evidence of a general memory reduction or Pareto dominance. No default
change is justified by these synthetic data alone. The benchmark is not
an independent kernel validation, a representative real mathematical
corpus, a confidence interval, or a cross-platform performance guarantee.
OS scheduling, allocator and process startup affect measurements.
Retain baseline and pruned as explicit choices; compare on a representative
corpus and quantify memory before choosing a default.

### Reproduction hashes

- `examples/search_benchmark.rs`: `764fca731861d923e0665f830a0dbb5ca25c79f4644d5a562a2c49f3dc135eeb`
- `src/library.rs`: `98b2dd4348efb41dac9c3904510f25d0153d15cb78463723ed0e73c1144693ca`
- `src/dependent.rs`: `f8d58cd44570f5140cc54a1d2df50ddee2f13e06aedb180c846900eac8259a90`
- `Cargo.lock`: `2307b57901e57adb0eced9087199168f8542f4a18971df64623943a032303572`
- `bench/measure_search.py`: `bc8285cc034d3737c39f65c7180d8e6afe79284a96341d01707bb6ed3d772578`
- `bench/search-raw-wsl2-20261217.csv`: `7a20c505576820916f35e4b55ce4b6e81d4c4b18a8ce4a92d918e0fb267c9723`
