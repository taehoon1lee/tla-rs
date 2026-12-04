# TLA+ Rust Port Comparison Benchmark (Memory-Capped Performance & 364-Model Accuracy)

This document evaluates **`tlc-rs`** (both pre-Issue #5 baseline `v0.0.1` / `d2cbc14` and post-Issue #5 `HEAD` `401da57` / `290e366`) side-by-side against **Java TLC 1.8.0** and three other open-source Rust-based TLA+ model checkers (**`mattzcarey/everystate`**, **`tlaplus-x/tlx`**, and **`fabracht/tla-rs`**). All measurements were run on the same machine (Windows 11 native + WSL2 Ubuntu Linux) under **explicit per-process memory caps**, comparing wall time, peak RSS, multi-worker scaling, and 364-model compatibility.

---

## 1. Tools Tested, Binary Sizes & Memory Guardrails

### 1.1 Tools & Stripped Binary Sizes

| Tool | Repository / Version | Execution Architecture | Tested Platforms | Stripped Binary Size |
|---|---|---|---|---|
| **Java TLC 1.8.0** | `tlaplus/tlaplus` v1.8.0 (`OpenJDK 25.0.4.1`) | JVM + SANY + TLC (`-XX:+UseParallelGC`) | Windows, WSL2 | `tla2tools.jar` + JVM |
| **`tlc-rs` (`v0.0.1`)** | Pre-Issue #5 baseline (`d2cbc14`) | AST/IR interpreter, Windows-only `FastAlloc` | Windows, WSL2 | 2.66 MiB (`2,793,392 B`, Linux) |
| **`tlc-rs` (`HEAD`)** | Post-Issue #5 (`401da57` / `290e366`) | Unix `FastAlloc`, `Node <=32B`, lock-free `AtomicFpTable`, `CheckPlan`, `DomPool`, worker-scaled `dep_memo_limit` | Windows (`gnu`), WSL2 (`linux-musl`, non-PGO) | **2.90 MiB** (Win `3,043,328 B`), **3.06 MiB** (`musl`, `3,209,520 B`) |
| **`everystate`** | `mattzcarey/everystate` `v0.4.6` | Rust TLC-compatible model checker (TLC CLI & `-tool` framing) | Windows, WSL2 | 3.11 MiB (Win), 3.92 MiB (Linux) |
| **`tlx`** | `tlaplus-x/tlx` `v0.2.0` | Cranelift JIT + background `gcc -O2` codegen + flattened state layout + interpreter fallback (`-tlc` mode) | WSL2 (no official Windows binary) | **180.3 MiB** (`189,099,528 B`, includes Cranelift) |
| **`fabracht/tla-rs`** | `fabracht/tla-rs` `v0.24.11` (`tla-checker`) | Interactive TUI / WASM / MCP checker (`--symbolic-integers`) | Windows | 3.81 MiB (`3,990,528 B`) |

> **Note on the `tlc-rs` Linux binary:** The WSL2 `tlc-rs (HEAD)` measurements use a **non-PGO** static binary cross-compiled from Windows for `x86_64-unknown-linux-musl` via `rust-lld`. Release Linux `glibc` builds produced with the 2-stage LLVM PGO workflow in CI are expected to perform even better.

### 1.2 Measurement Methodology & Memory Caps

All runs redirected stdout/stderr to temporary files (avoiding pipe deadlocks) and used fresh isolated `-metadir` directories. Performance runs were executed sequentially one process at a time; the 364-model accuracy sweeps used `-j 4` bounded parallelism.

| Suite | Environment | Memory Cap & Polling | Timeout | Notes |
|---|---|---|---|---|
| **Performance (15 models 1W + 4 models 4W/8W)** | Windows 11 native | **6 GB** (`fabracht`: **2 GB**), `GetProcessMemoryInfo` polled every 50 ms (`max(WorkingSet, PagefileUsage)`; Java: `WorkingSetSize`, `-Xmx6g`) | 60 s (`fabracht`: 20 s) | Best of 2 runs if < 5 s; Peak RSS recorded |
| **Performance (15 models 1W + 4 models 4W/8W)** | WSL2 Ubuntu (`6.18.58.1`, glibc 2.39) | **6 GB** (`VmRSS` in `/proc/<pid>/status` polled every 20 ms -> `SIGKILL` on breach; Peak RSS via `wait4` `ru_maxrss`) | 60 s | `tlx` measured separately for cold & warm cache (4W/8W use shared warm cache) |
| **364-Model Accuracy Sweep (`everystate`, `fabracht`)** | Windows 11 (`-j 4`) | `everystate` **2 GB** / `fabracht` **1.5 GB** (`GetProcessMemoryInfo` 50 ms polling) | `everystate` 30 s / `fabracht` 15 s | Exact 364 scored models from `harness/corpus.json` (`150 ex/*` + `214 tt/*`) |
| **364-Model Accuracy Sweep (`tlx`)** | WSL2 Ubuntu (`-j 4`) | `tlx` **2 GB** (`VmRSS` 20 ms polling) | 30 s | Passes `-I` for `CommunityModules` and `tla-library` |

---

## 2. Executive Summary (1-Worker Performance, Peak RSS & 364-Model Parity)

| Platform | Tool | 15-Model `OK` | Common 14 Total Time | Common 14 Geomean (vs Java) | Geomean (vs `tlc-rs` HEAD) | Peak RSS Median / Max |
|---|---|---:|---:|---:|---:|---:|
| **Windows** | Java TLC 1.8.0 | **15 / 15** | 150.94 s | 1.00× | 0.33× | 1,357.4 MB / 2,260.5 MB |
| **Windows** | `tlc-rs` (`v0.0.1`) | **15 / 15** | 59.05 s *(15-model: 60.37 s)* | 2.77× *(15-model: 2.80×)* | — | 95.7 MB / 543.3 MB |
| **Windows** | **`tlc-rs` (`HEAD`)** | **15 / 15** | **55.76 s** *(15-model: **57.08 s**)* | **2.99×** *(15-model: **3.01×**)* | **1.00×** | 58.0 MB / 320.3 MB |
| **Windows** | `everystate` v0.4.6 | 14 / 15 *(SpanTreeRandom mismatch)* | 70.72 s | 2.78× | 0.93× | **35.0 MB** / **127.1 MB** |
| **Windows** | `fabracht/tla-rs` v0.24.11 | 2 / 15 *(12 err, 1 timeout)* | — *(2 models: 12.15 s)* | 0.69× *(2 models)* | 0.15× *(2 models)* | — |
| **WSL2** | Java TLC 1.8.0 | **15 / 15** | 169.03 s | 1.00× | 0.32× | 2,175.6 MB / 2,365.7 MB |
| **WSL2** | `tlc-rs` (`v0.0.1`) | **15 / 15** | 72.69 s *(15-model: 74.12 s)* | 2.60× *(15-model: 2.65×)* | — | 111.2 MB / 651.4 MB |
| **WSL2** | **`tlc-rs` (`HEAD`, `musl`)** | **15 / 15** | **62.83 s** *(15-model: **64.16 s**)* | **3.16×** *(15-model: **3.21×**)* | **1.00×** | 52.8 MB / 314.7 MB |
| **WSL2** | **`tlx` v0.2.0** (`-seed 1`) | **15 / 15** | **25.16 s** *(15-model: **25.37 s**)* | **9.47×** *(15-model: **10.13×**)* | **3.16×** *(14-model: 3.00×)* | 144.2 MB / 259.6 MB |
| **WSL2** | `everystate` v0.4.6 | 14 / 15 *(SpanTreeRandom mismatch)* | 71.25 s | 3.31× | 1.05× | **37.8 MB** / **117.2 MB** |

> **Key Takeaways:** After Issue #5 optimizations, **`tlc-rs` (`HEAD`)** keeps max Peak RSS at **315–320 MB** on both Windows and WSL2 (**~86% lower** than Java's ~2.3 GB), finishes the 1W Linux suite **faster than `everystate`** (62.83 s vs 71.25 s), and beats `everystate` on both wall time and memory at 8 workers on `EWD998Small` and `MCbtree`. **`tlx`** achieves **3.16×** higher single-worker throughput than `tlc-rs` via Cranelift JIT and flattened state layouts (except on `MCKVsnap` / `SlidingPuzzles`), trading off a **180 MB** binary, no Windows release, and several TLC 1.8.0 semantic divergences on `tt/*`.

---

## 3. 364-Model Accuracy & Compatibility Sweep (Memory-Capped)

All tools were scored against the Java TLC 1.8.0 golden suite in `harness/corpus.json` (**364 models**: `150 ex/*` real-world examples + `214 tt/*` TLC regression tests; comprising `217` passes + `102` violations = **319 pass/violation models**, plus `45` intentional parse/eval/config error tests).

### 3.1 Classification Breakdown

| Tool | Cap / Timeout | **Exact Match (`exact_verdict`)** | `ex/*` (150) | `tt/*` (214) | `pass+violation` (319) | `verdict_only` *(diff error/counts)* | **`wrong_verdict` *(false pass/viol)*** | `tool_error` *(unsupported/parse)* | `OOM` *(killed at cap)* | `Timeout` |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **`tlc-rs` (`HEAD`)** | `--gate` | **364 / 364 (100.0%)** | **150 / 150** | **214 / 214** | **319 / 319** | 0 | **0** | 0 | 0 | 0 |
| **`tlx` v0.2.0** | 2 GB RSS / 30 s | **329 / 364 (90.4%)** | **150 / 150** | 179 / 214 | 308 / 319 | 17 | **16** | 1 | 0 | 1 |
| **`everystate` v0.4.6** | 2 GB / 30 s | **321 / 364 (88.2%)** | 147 / 150 | 174 / 214 | 304 / 319 | 31 | **7** | 3 | 0 | 2 |
| **`fabracht/tla-rs`** | 1.5 GB / 15 s | **121 / 364 (33.2%)** | 53 / 150 | 68 / 214 | 121 / 319 | 43 | **18** | 177 | **2** | 3 |

*(Note: `tlc-rs` also matches action labels, state traces, error text, and statistics on `harness/check.py --gate` 364/364, plus SANY `syntax 1140/1140` / `parse 1132/1140`.)*

### 3.2 Root Causes of Mismatches & Failures

1. **`tlc-rs` (`HEAD`) — `364 / 364` (100% including full trace parity)**
   - Direct port of SANY and TLC 1.8.0 semantics, error codes, PRNG (`-seed`), and counterexample ordering.

2. **`tlx` v0.2.0 — `329 / 364` (`150/150` on `ex/*`, `179/214` on `tt/*`)**
   - **`150/150` on `ex/*` when `-seed 1` is passed:** With `-seed 1`, `RandomElement` matches Java TLC identically on `ex/SpanningTree/SpanTreeRandom` (`18,951` distinct states, `0.202 s`, `73.3 MB`).
   - **16 `wrong_verdict` cases (all in `tt/*`):**
     - **9 `\cdot` action-composition tests** (`tt/ActionComposition*`, `tt/CdotWithContext*`, `tt/ChainedCdotsTest`): Java TLC 1.8.0 aborts with `failure_spec_eval` (unsupported `\cdot`), whereas `tlx` implements `\cdot` evaluation and reports `pass` or `violation`.
     - **3 `-continue` exit-code tests** (`tt/ContinueTest`, `tt/DoInitFunctorInvariantContinueTest`, `tt/DistributedDoInitFunctorInvariantContinueTest`): Java TLC 1.8.0 exits `0` when completing an exhaustive `-continue` search with invariant violations, whereas `tlx`, `everystate`, and `fabracht` all exit `12`.
     - **4 other `tt/*` divergences:** Java `.class` module override (`tt/UserModuleOverrideTest`), 2 `ASSUME` tests (`tt/KSubsetAssumeTest`, `tt/ValueSemanticsAssumeTest` — missed assumption violations), and `tt/Github696Test`.
   - **17 `verdict_only`:** Error classification differences (12) and state-count/trace differences (5).
   - **1 timeout (`tt/BugzillaBug279Test`), 1 semantic/parse error, 0 OOM.** Total sweep time: `84.50 s`, max RSS `1,015.5 MB`, median `47.9 MB`.

3. **`everystate` v0.4.6 — `321 / 364` (`147/150` on `ex/*`, `174/214` on `tt/*`)**
   - **3 non-exact `ex/*` models:**
     - `ex/SpanningTree/SpanTreeRandom`: Uses a different PRNG even with `-seed 1`, exploring `65,396` distinct states instead of `18,951` (`verdict_only`).
     - `ex/dag-consensus/TLCSailfish1` and `ex/ewd998/EWD998PCal`: Hit the **30 s timeout**.
   - **7 `wrong_verdict` (`tt/*`):** Same 3 `-continue` exit-code divergences + `UserModuleOverrideTest` + `tt/Github687specDTest` (false pass on config error), `tt/InitialLivenessEvaluationErrorTest`, and `tt/ModuleSemanticsAssumeTest` (missed `ASSUME` violation).
   - **3 `tool_error` (`tt/*`):** `tt/Github461Test`, `tt/NormalizationLivenessTest`, `tt/NormalizationTLCSetTest`.
   - **31 `verdict_only`:** Error exit-code differences (22) and state-count/trace differences (9). Total sweep time: `202.34 s`, max RSS `975.8 MB`, median `15.5 MB`.

4. **`fabracht/tla-rs` v0.24.11 — `121 / 364` (`53/150` on `ex/*`, `68/214` on `tt/*`)**
   - **177 `tool_error`:** Unimplemented standard/community modules (`missing_module`: 61, e.g. `TLAPS`, `UndirectedGraphs`, `NaturalsInduction`), parser limitations (`THEOREM`, operator syntax), `[A]_v` evaluation limits, and `Init` extraction restrictions.
   - **18 `wrong_verdict` (`tt/*`):** Includes the 3 `-continue` tests plus evaluation/config error tests misclassified as invariant/liveness violations (e.g. `EmptySubsetEqTest`, `EvaluatingValueTest`, `ActionLevelPropETest`) and 3 missed liveness violations.
   - **2 `OOM` kills at 1.5 GB cap:** `ex/MultiPaxos-SMR/MultiPaxos_MC_small` and `tt/Github1389ViolatedTest` (`max_rss = 1,511.4 MB`). *(Without `--symbolic-integers`, enumerating infinite sets like `Int` causes immediate ~2.4 GB/s allocation spikes and OOMs.)*
   - **3 timeouts (15 s):** `MCLamportMutex`, `Paxos`, `AssignmentInitExpensiveTest`.

---

## 4. Windows 11 Native Performance & Peak RSS (6 GB Cap)

### 4.1 Single-Worker Per-Model Results (15 FULL Models)

| Model | Java TLC 1.8.0 | `tlc-rs` (`HEAD`) | `everystate` v0.4.6 | `fabracht/tla-rs` *(2 GB cap)* |
|---|---:|---:|---:|---:|
| `SlidingPuzzles` | 1.57 s (451.6 MB) | **1.12 s** (**9.9 MB**) | **1.12 s** (25.0 MB) | 5.24 s (31.4 MB) `OK` |
| `SimpleRegular` | 3.64 s (1,256.9 MB) | **1.87 s** (54.1 MB) | 2.18 s (**52.5 MB**) | `ERR` (7.2 MB) |
| `MCDisruptor_MPMC` | 3.08 s (1,206.6 MB) | **1.87 s** (**18.5 MB**) | 1.97 s (25.0 MB) | `ERR` (7.8 MB) |
| `MCFlashWithMutexLive` | 10.98 s (1,210.3 MB) | 0.72 s (62.7 MB) | **0.26 s** (**25.2 MB**) | 6.91 s (45.1 MB) `OK` |
| `EWD998Small` | 24.93 s (2,260.5 MB) | **16.67 s** (191.5 MB) | 21.85 s (**127.1 MB**) | `ERR` (7.2 MB) |
| `MCLamportMutex` | 11.29 s (2,195.4 MB) | **8.03 s** (**114.8 MB**) | 8.32 s (119.6 MB) | `TIMEOUT` (109.1 MB) |
| `MCbtree` | 25.79 s (1,357.4 MB) | **6.00 s** (67.5 MB) | 10.39 s (**41.4 MB**) | `ERR` (7.0 MB) |
| `MCBakery` | 7.87 s (1,863.9 MB) | **4.34 s** (201.8 MB) | 6.35 s (**81.7 MB**) | `ERR` (7.5 MB) |
| `VoteProof` | 9.73 s (1,825.9 MB) | **2.83 s** (51.4 MB) | 5.14 s (**18.7 MB**) | `ERR` (7.3 MB) |
| `SpanTreeRandom` | 4.39 s (1,174.4 MB) | **1.32 s** (**58.0 MB**) | *2.48 s (65.3 MB) mismatch* | `ERR` (7.4 MB) |
| `MCKVsnap` | 8.97 s (1,792.8 MB) | **2.93 s** (320.3 MB) | 5.55 s (**69.3 MB**) | `ERR` (7.4 MB) |
| `AllocatorImplementation` | 7.06 s (1,778.1 MB) | 3.13 s (122.7 MB) | **2.38 s** (**35.8 MB**) | `ERR` (7.0 MB) |
| `bcastByz` | 12.05 s (1,772.9 MB) | 2.23 s (54.5 MB) | **1.22 s** (**34.3 MB**) | `ERR` (7.2 MB) |
| `YoYoAllGraphs` | 5.45 s (1,241.7 MB) | 2.93 s (53.7 MB) | **2.13 s** (**33.8 MB**) | `ERR` (7.4 MB) |
| `ElevatorLivenessMedium` | 18.54 s (1,164.9 MB) | **1.07 s** (32.5 MB) | 1.87 s (**20.2 MB**) | `ERR` (19.8 MB) |
| **Common 14 Sum / Geomean** | **150.94 s** (1.00×) | **55.76 s** (**2.99×**) | 70.72 s (2.78×) | — |

### 4.2 Windows Multi-Worker Scaling (4W / 8W) & Issue #5 Impact

| Model | Workers | Java TLC | `tlc-rs` (`v0.0.1`) | **`tlc-rs` (`HEAD`)** | Issue #5 Delta (`v0.0.1 -> HEAD`) | `everystate` v0.4.6 |
|---|---:|---:|---:|---:|---|---:|
| `EWD998Small` | 4W | 7.664 s (2,334.7 MB) | 6.757 s (409.5 MB) | **5.369 s** (217.2 MB) | **1.26× faster / -47.0% RSS** | 6.808 s (181.4 MB) |
| `EWD998Small` | 8W | 5.316 s (2,381.1 MB) | 3.994 s (747.5 MB) | **3.134 s** (**219.8 MB**) | **1.27× faster / -70.6% RSS** | 3.988 s (228.6 MB) |
| `MCLamportMutex` | 4W | 4.293 s (2,316.6 MB) | 3.185 s (152.3 MB) | 2.681 s (**52.5 MB**) | **1.19× faster / -65.5% RSS** | **2.479 s** (125.6 MB) |
| `MCLamportMutex` | 8W | 3.703 s (2,309.4 MB) | 1.825 s (65.9 MB) | 1.777 s (**55.2 MB**) | **1.03× / -16.2% RSS** | **1.471 s** (171.6 MB) |
| `MCbtree` | 4W | 8.120 s (2,227.6 MB) | 3.283 s (650.6 MB) | **2.178 s** (96.4 MB) | **1.51× faster / -85.2% RSS** | 3.082 s (**95.2 MB**) |
| `MCbtree` | 8W | 5.473 s (2,260.5 MB) | 1.924 s (680.0 MB) | **1.425 s** (**99.9 MB**) | **1.35× faster / -85.3% RSS** | 1.824 s (134.7 MB) |
| `SimpleRegular` | 4W | 1.724 s (1,267.6 MB) | 0.919 s (51.4 MB) | **0.819 s** (**39.7 MB**) | **1.12× faster / -22.8% RSS** | **0.818 s** (137.0 MB) |
| `SimpleRegular` | 8W | 1.575 s (1,269.8 MB) | 0.668 s (57.1 MB) | 0.667 s (**42.3 MB**) | -25.9% RSS | **0.516 s** (191.8 MB) |

---

## 5. WSL2 Ubuntu Linux Performance & Peak RSS (6 GB Cap)

### 5.1 Single-Worker Per-Model Results (`tlx` Cold/Warm Breakdown Included)

| Model | Java TLC 1.8.0 | `tlc-rs` (`HEAD`, `musl`) | `tlx` v0.2.0 *(cold / warm, -seed 1)* | `everystate` v0.4.6 |
|---|---:|---:|---:|---:|
| `SlidingPuzzles` | 1.88 s (550.4 MB) | 1.21 s (**15.5 MB**) | 2.00 s (2.00 / 2.28, 95.6 MB) | **1.09 s** (26.8 MB) |
| `SimpleRegular` | 4.80 s (1,261.6 MB) | 2.10 s (**43.8 MB**) | **0.67 s** (0.67 / 0.81, 74.9 MB) | 2.10 s (56.5 MB) |
| `MCDisruptor_MPMC` | 4.30 s (1,196.2 MB) | 2.06 s (**15.5 MB**) | **0.30 s** (0.32 / 0.30, 108.5 MB) | 2.06 s (26.8 MB) |
| `MCFlashWithMutexLive` | 13.18 s (2,218.2 MB) | 0.83 s (58.0 MB) | 0.30 s (0.34 / 0.30, 186.0 MB) | **0.22 s** (**26.7 MB**) |
| `EWD998Small` | 28.72 s (2,365.7 MB) | 19.84 s (177.2 MB) | **7.02 s** (7.02 / 7.02, 177.5 MB) | 22.29 s (**117.0 MB**) |
| `MCLamportMutex` | 13.41 s (2,332.8 MB) | 8.94 s (**100.6 MB**) | **3.61 s** (3.77 / 3.61, 145.1 MB) | 8.69 s (117.2 MB) |
| `MCbtree` | 28.10 s (2,246.5 MB) | 6.74 s (59.3 MB) | **2.50 s** (2.50 / 2.54, 235.7 MB) | 10.51 s (**46.2 MB**) |
| `MCBakery` | 9.80 s (2,226.8 MB) | 4.68 s (185.8 MB) | **1.05 s** (1.13 / 1.05, 157.6 MB) | 6.29 s (**90.3 MB**) |
| `VoteProof` | 10.95 s (2,189.4 MB) | 3.11 s (47.6 MB) | **0.38 s** (0.38 / 0.38, 259.6 MB) | 5.02 s (**21.3 MB**) |
| `SpanTreeRandom` | 5.25 s (1,189.5 MB) | 1.33 s (**52.8 MB**) | **0.20 s** (0.23 / 0.20, 79.9 MB) | *2.52 s (70.9 MB) mismatch* |
| `MCKVsnap` | 12.00 s (2,175.6 MB) | **3.21 s** (314.7 MB) | 4.62 s (4.66 / 4.62, 105.9 MB) | 5.61 s (**73.2 MB**) |
| `AllocatorImplementation` | 9.38 s (2,152.0 MB) | 3.45 s (117.6 MB) | **0.83 s** (0.85 / 0.83, 143.9 MB) | 2.32 s (**38.3 MB**) |
| `bcastByz` | 13.70 s (2,228.6 MB) | 2.36 s (50.3 MB) | **0.91 s** (0.93 / 0.91, 89.8 MB) | 1.13 s (**37.3 MB**) |
| `YoYoAllGraphs` | 6.37 s (1,453.8 MB) | 3.13 s (48.4 MB) | **0.79 s** (0.79 / 0.83, 256.1 MB) | 2.12 s (**37.1 MB**) |
| `ElevatorLivenessMedium` | 12.41 s (2,173.7 MB) | 1.19 s (27.0 MB) | **0.18 s** (0.20 / 0.18, 144.2 MB) | 1.80 s (**22.9 MB**) |
| **Common 14 Sum / Geomean** | 169.03 s (1.00×) | **62.83 s** (**3.16×**) | **25.16 s** (**9.47×**) | 71.25 s (3.31×) |

- **`tlx` Cold vs. Warm Cache:** Total 15-model time is `25.80 s` (cold) vs `25.87 s` (warm) — virtually identical because `tlx` executes via Cranelift JIT immediately while compiling `gcc -O2` kernels asynchronously in the background. However, on dynamic/symmetry-heavy specs where flat layout compilation helps less (`MCKVsnap`: `4.62 s` vs `tlc-rs` `3.21 s`; `SlidingPuzzles`: `2.00 s` vs `tlc-rs` `1.21 s`), `tlc-rs` is faster.

### 5.2 WSL2 Multi-Worker Scaling (4W / 8W) & Issue #5 Impact

| Model | Workers | Java TLC | `tlc-rs` (`v0.0.1`) | **`tlc-rs` (`HEAD`, `musl`)** | Issue #5 Delta (`v0.0.1 -> HEAD`) | `tlx` v0.2.0 | `everystate` v0.4.6 |
|---|---:|---:|---:|---:|---|---:|---:|
| `EWD998Small` | 4W | 11.601 s (2,445.8 MB) | 9.104 s (495.6 MB) | 6.053 s (212.1 MB) | **1.50× faster / -57.2% RSS** | **2.239 s** (**197.1 MB**) | 7.282 s (206.8 MB) |
| `EWD998Small` | 8W | 18.622 s (2,385.2 MB) | 5.658 s (894.0 MB) | 3.674 s (**207.1 MB**) | **1.54× faster / -76.8% RSS** | **1.332 s** (214.1 MB) | 4.197 s (268.1 MB) |
| `MCLamportMutex` | 4W | 5.737 s (2,333.0 MB) | 3.651 s (68.2 MB) | 2.965 s (**45.4 MB**) | **1.23× faster / -33.4% RSS** | **1.090 s** (161.8 MB) | 2.581 s (143.0 MB) |
| `MCLamportMutex` | 8W | 9.475 s (2,361.3 MB) | 2.179 s (69.5 MB) | 1.796 s (**47.3 MB**) | **1.21× faster / -31.9% RSS** | **0.606 s** (208.3 MB) | 1.533 s (209.5 MB) |
| `MCbtree` | 4W | 8.883 s (2,293.9 MB) | 4.176 s (753.9 MB) | 2.400 s (**89.6 MB**) | **1.74× faster / -88.1% RSS** | **0.989 s** (225.1 MB) | 3.065 s (113.1 MB) |
| `MCbtree` | 8W | 6.141 s (2,298.4 MB) | 2.524 s (774.1 MB) | 1.513 s (**93.3 MB**) | **1.67× faster / -87.9% RSS** | **0.748 s** (244.3 MB) | 1.816 s (162.0 MB) |
| `SimpleRegular` | 4W | 2.824 s (1,261.4 MB) | 0.908 s (45.3 MB) | 0.847 s (**34.5 MB**) | **1.07× / -23.8% RSS** | **0.222 s** (81.6 MB) | 0.787 s (155.8 MB) |
| `SimpleRegular` | 8W | 4.257 s (1,269.5 MB) | 0.625 s (49.3 MB) | 0.606 s (**38.5 MB**) | **1.03× / -21.9% RSS** | **0.162 s** (95.1 MB) | 0.505 s (233.4 MB) |

> **Issue #5 Linux Gains:**
> - **1-Worker (15 models):** Total time dropped `74.12 s -> 64.16 s` (**1.164× geomean speedup**), median Peak RSS `111.2 -> 52.8 MB`, and max Peak RSS `651.4 -> 314.7 MB` (**-51.7%**), driven by Unix `FastAlloc`, `<=32B Node` AST, `H4`/`H21`/`H27`, and dropping expanded `Rec.vals` in BFS.
> - **8-Worker:** `EWD998Small` sped up **1.54×** with **-76.8% RSS** (`894.0 -> 207.1 MB`), and `MCbtree` sped up **1.67×** with **-87.9% RSS** (`774.1 -> 93.3 MB`). Lock-free `AtomicFpTable`, `CheckPlan` + label caching, shared `&SpecObj`, `DomPool` domain interning, and worker-scaled `dep_memo_limit` hold 8-worker Peak RSS flat around **~207 MB** — lower than both `tlx` (`214.1 MB`, `244.3 MB`) and `everystate` (`268.1 MB`, `162.0 MB`).

---

## 6. Feature & Architecture Matrix + Conclusions

| Dimension | Java TLC 1.8.0 | `tlc-rs` (`HEAD`) | `everystate` v0.4.6 | `tlx` v0.2.0 | `fabracht/tla-rs` v0.24.11 |
|---|---|---|---|---|---|
| **Execution Engine** | JVM bytecode interpreter | AST/IR interpreter + incremental `CheckPlan` + PGO | AST/IR interpreter + compact values | Cranelift JIT + `gcc -O2` + flat state layout | Tree-walking interpreter |
| **364-Model TLC Parity** | Baseline (`100%`) | **364 / 364 (100%, trace-exact)** | 321 / 364 (`ex/*` 147/150) | 329 / 364 (`ex/*` 150/150) | 121 / 364 (`ex/*` 53/150) |
| **Liveness / Temporal Checking** | Full | Full (`--gate` passing) | Supported (`TLCSailfish1` timed out) | Supported (`ex/*` 150/150) | Partial (`--check-liveness`) |
| **SYMMETRY / VIEW / CommunityModules** | Full | Full (`--lib`) | Partial (no `-I`, diff `-seed` PRNG) | Full (`-I`, `-seed` compatible) | Partial |
| **External Runtime / Toolchain Deps** | Requires JRE | **None (pure Rust `std`)** | External Rust crates | Optional `gcc` + embedded Cranelift | External Rust crates |
| **Supported OSes** | Windows / Linux / macOS | Windows / Linux / macOS | Windows / Linux / macOS | Linux / macOS *(no Windows)* | Windows / Linux / macOS / WASM |
| **Standout Strengths** | Reference ecosystem standard | **2.9–3.1 MiB zero-dep single binary + 100% TLC drop-in** | SQLite disk state store (`-store`), trace conformance, `-simulate` | **Highest raw throughput (~10× vs Java)**, checkpoint/spill | Interactive TUI (`-i`), parameter sweeps, WASM, MCP |

### Conclusions

1. **Best for drop-in Java TLC compatibility & cross-platform portability: `tlc-rs` (`HEAD`)**
   - Only Rust implementation achieving **364 / 364** exact parity (exit codes, `-tool` messages, counterexample traces) while delivering **3.01×** (Windows) / **3.21×** (WSL2 `musl`, non-PGO) speedups over Java TLC in a **~3 MiB dependency-free binary** and cutting 8-worker Peak RSS by **>90% vs Java** (`2.39 GB` -> `207 MB` on `EWD998Small`).
2. **Best for raw single-host Linux/macOS throughput: `tlx` v0.2.0**
   - Cranelift JIT + flat state layouts run **2.5–3.2×** faster than `tlc-rs` and **~9.5–10×** faster than Java across most specs (`150/150` on `ex/*`), at the cost of a **180 MiB** binary, no Windows release, and minor divergences on TLC edge tests (`tt/*`: `\cdot` support, `-continue` exit codes).
3. **Best for low-RSS single-worker footprint & disk-backed / conformance runs: `everystate` v0.4.6**
   - Smallest 1W median RSS (**35–38 MB**) plus SQLite storage and trace conformance, though it showed PRNG divergence on `SpanTreeRandom`, 2 timeouts at 30 s, and higher 8-worker RSS (`268 MB` on `EWD998Small`).
4. **Best for interactive TUI & browser WASM exploration: `fabracht/tla-rs` v0.24.11**
   - Great interactive workflow and WASM embedding, but limited coverage (**121 / 364**) and memory/parser constraints make it unsuitable as a drop-in TLC replacement on full corpora.

---

## 7. Raw Measurement Data

All raw JSON measurements used to compute the tables above are archived in the repository:

- [`docs/benchmarks/results_win_v001.json`](benchmarks/results_win_v001.json): Windows 11 native timings & Peak RSS (pre-Issue #5 `v0.0.1`)
- [`docs/benchmarks/results_win_v2.json`](benchmarks/results_win_v2.json): Windows 11 native timings & Peak RSS (post-Issue #5 `HEAD` + `fabracht` `--symbolic-integers`)
- [`docs/benchmarks/results_wsl_v001.json`](benchmarks/results_wsl_v001.json): WSL2 Linux timings & Peak RSS (pre-Issue #5 `v0.0.1`)
- [`docs/benchmarks/results_wsl_v2.json`](benchmarks/results_wsl_v2.json): WSL2 Linux timings & Peak RSS (post-Issue #5 `HEAD` `linux-musl` + `tlx` `-seed 1` cold & warm)
- [`docs/benchmarks/accuracy_win.json`](benchmarks/accuracy_win.json): Windows 364-model accuracy sweep (`everystate` 2 GB / 30 s, `fabracht` 1.5 GB / 15 s)
- [`docs/benchmarks/accuracy_wsl.json`](benchmarks/accuracy_wsl.json): WSL2 364-model accuracy sweep (`tlx` 2 GB RSS / 30 s, `-seed 1`)
