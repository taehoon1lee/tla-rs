# tlc-rs

[![CI](https://github.com/taehoon1lee/tla-rs/actions/workflows/ci.yml/badge.svg)](https://github.com/taehoon1lee/tla-rs/actions/workflows/ci.yml)
[![Release](https://img.shields.io/github/v/release/taehoon1lee/tla-rs)](https://github.com/taehoon1lee/tla-rs/releases/latest)
[![License: MIT](https://img.shields.io/badge/license-MIT-blue.svg)](LICENSE)
[![Compatibility: 364/364](https://img.shields.io/badge/Java_TLC_compatibility-364%2F364-brightgreen)](#compatibility)
[![Performance: ~4x faster](https://img.shields.io/badge/speedup-~4x_vs_Java_TLC-blue)](#performance)

`tla-rs` / `tlc-rs` is a pure-Rust implementation of **TLC**, the TLA+ (`tlaplus`) model checker, and **SANY**, the
TLA+ front end, ported from [TLA+ tools 1.8.0](https://github.com/tlaplus/tlaplus/releases/tag/v1.8.0).

`tlc-rs` aims to give **the same answers as Java TLC** (exit codes, messages, state counts, counterexample
traces) without being slower. It compiles to a single native binary with no JVM required.

- **Drop-in compatible**: 364 / 364 TLC models identical to Java TLC 1.8.0 (exit codes, state counts, counterexample traces, `-tool` output)
- **~4x faster overall** (up to 16x on individual benchmarks), with multi-threaded `-workers N` scaling
- **Single native binary**: no JVM required (Windows, Linux, macOS)
- **Zero external dependencies**: pure Rust, standard library only

## Table of Contents

- [Features](#features)
- [Compatibility](#compatibility)
- [Performance](#performance)
- [Getting Started](#getting-started)
- [Usage](#usage)
- [Project Structure](#project-structure)
- [Development](#development)
- [AI-Assisted Development Loop](#ai-assisted-development-loop)
- [Contributing](#contributing)
- [Acknowledgments](#acknowledgments)
- [License](#license)

## Features

- **SANY front end**: lexer, parser, module resolution, semantic analysis and level checking.
- **Model checking**: breadth-first search for safety properties (invariants, deadlock, assertions) and
  liveness checking for temporal properties.
- **TLC-compatible output**, including the machine-readable `-tool` format used by IDE integrations.
- **Built-in modules**: the TLA+ standard modules are embedded in the binary, and the Java overrides of the
  standard and [Community Modules](https://github.com/tlaplus/CommunityModules) used by the test corpus are
  implemented natively.
- **Parallel search**: `-workers N` explores the state graph on multiple threads.
- **No external dependencies**: pure Rust, standard library only.

## Compatibility

`tlc-rs` is tested against golden outputs produced by the official Java tools. Status as of 2026-11-28
(commit `551888d`):

| Corpus | Compared | Identical to Java |
|---|---|---|
| TLC models (TLA+ Examples and TLC's own test models) | exit code, errors, state counts, counterexamples, output | 364 / 364 |
| SANY modules, parse only (`-s`) | exit code, error kind, files parsed | 1140 / 1140 |
| SANY modules, full analysis | exit code, error kind, module processing order | 1132 / 1140 |
| SANY modules, full analysis and error text | the above plus the error message | 1126 / 1140 |

Not covered by the model-checking figure: 13 long-running models (79–495 s in Java) that are skipped in the
default run, and 7 models on which Java TLC exceeds the 600 s timeout.

Timestamps, progress reports and fingerprint collision estimates are not compared.

### Limitations

- Only the [command-line options listed below](#tlc-options) are supported. Other TLC options, such as
  `-simulate`, are rejected.
- User-defined Java module overrides (`.class` files) are supported only for very simple method bodies that
  return constant values.
- Features that have not been ported are reported with message code `9999` (exit code 199). An internal
  failure is reported with code `9998` (exit code 198). Please treat the latter as a bug.

## Performance

All measurements use process wall time, including start-up, with identical output.

**Whole corpus.** On the 364 scored models with one worker, `tlc-rs` takes 183 s in total and Java TLC takes
756 s (about 4x faster). Treat these totals as approximate: models run two at a time, and the Java reference
times were recorded under parallel load (Java running alone is 7–19 % faster).

**Benchmark set.** The 15 models used to judge performance changes, ordered from closest to Java to furthest
ahead. They were measured sequentially on the same machine against Java running alone (best of two runs,
commit `78655c3`, one worker):

| Model | Java | tlc-rs | tlc-rs / Java |
|---|---:|---:|---:|
| lamport_mutex/MCLamportMutex | 11.39 s | 8.94 s | 0.79 |
| SlidingPuzzles/SlidingPuzzles | 1.53 s | 1.14 s | 0.75 |
| ewd998/EWD998Small | 25.36 s | 17.42 s | 0.69 |
| Disruptor/MCDisruptor_MPMC | 3.08 s | 2.03 s | 0.66 |
| Bakery-Boulangerie/MCBakery | 7.79 s | 4.77 s | 0.61 |
| YoYo/YoYoAllGraphs | 5.29 s | 2.95 s | 0.56 |
| TeachingConcurrency/SimpleRegular | 3.75 s | 1.96 s | 0.52 |
| allocator/AllocatorImplementation | 6.88 s | 3.22 s | 0.47 |
| KeyValueStore/MCKVsnap | 8.96 s | 3.00 s | 0.34 |
| SpanningTree/SpanTreeRandom | 4.36 s | 1.30 s | 0.30 |
| byzpaxos/VoteProof | 9.90 s | 2.91 s | 0.29 |
| btree/MCbtree | 26.24 s | 7.03 s | 0.27 |
| bcastByz/bcastByz | 11.67 s | 2.25 s | 0.19 |
| MultiCarElevator/ElevatorLivenessMedium | 18.16 s | 1.38 s | 0.08 |
| FlashProtocol/MCFlashWithMutexLive | 11.02 s | 0.69 s | 0.06 |

**Parallel scaling** by number of workers, measured when the parallel search was added (later single-thread
optimizations are not reflected):

| Model | 1 | 4 | 8 | 16 |
|---|---:|---:|---:|---:|
| EWD998Small | 23.4 s | 7.6 s | 4.6 s | 3.5 s |
| MCLamportMutex | 11.4 s | 3.5 s | 2.1 s | 1.6 s |
| MCbtree | 9.2 s | 3.4 s | 2.1 s | 1.6 s |
| SimpleRegular | 2.7 s | 1.0 s | 0.7 s | 0.6 s |

Details of every optimization, including the rejected ones, are in [`loop/PERF.md`](loop/PERF.md) and
[`loop/PERF_RESEARCH.md`](loop/PERF_RESEARCH.md). Side-by-side benchmarks and 364-model compatibility comparisons
against Java TLC and other Rust ports (`everystate`, `tlx`, `fabracht/tla-rs`) are documented in
[`docs/BENCHMARK_COMPARISON.md`](docs/BENCHMARK_COMPARISON.md).

## Getting Started

### Prerequisites

- Windows, Linux or macOS. The project is developed, compared with Java and benchmarked on x86-64 Windows. Its
  custom memory allocator is used only there; other platforms use the system allocator, and their performance has
  not been measured.
- A stable [Rust toolchain](https://rustup.rs/). The project is developed with `x86_64-pc-windows-gnu`; no C or
  C++ compiler is required.

Running the comparison tests additionally requires the tools listed under [Development](#development).

### Installation

#### Prebuilt binaries

Download an archive for your platform from [GitHub Releases](https://github.com/taehoon1lee/tla-rs/releases/latest):

- Windows (x86-64): `tlc-rs-<version>-windows-x86_64.zip`
- Linux (x86-64, glibc 2.35+): `tlc-rs-<version>-linux-x86_64.tar.gz`
- macOS (Apple Silicon): `tlc-rs-<version>-macos-arm64.tar.gz`
- macOS (Intel): `tlc-rs-<version>-macos-x86_64.tar.gz`

SHA-256 checksums for all archives are provided in `SHA256SUMS.txt`.

#### Build from source

```bash
git clone https://github.com/taehoon1lee/tla-rs.git
cd tla-rs
cargo build --release
```

The binary is written to `target/release/tlc-rs` (`tlc-rs.exe` on Windows). To install it into Cargo's binary
directory instead:

```bash
cargo install --path crates/tlc-cli
```

### Releases

Pushing a version tag such as `v0.1.0` runs [`.github/workflows/release.yml`](.github/workflows/release.yml). It
builds binaries for Windows (x86-64), Linux (x86-64, glibc 2.35 or later) and macOS (Apple Silicon and Intel),
runs the unit tests and a smoke test on each, and attaches the archives and their SHA-256 checksums to a GitHub
release. A tag with a suffix, such as `v0.2.0-rc1`, is published as a pre-release.

## Usage

```text
tlc-rs [--lib DIR]... tlc  [OPTIONS] SPEC             # model check (like java tlc2.TLC)
tlc-rs [--lib DIR]... sany [-s] [-error-codes] FILE   # parse and analyze (like java tla2sany.SANY)
```

### Example

`Counter.tla`:

```tla
---- MODULE Counter ----
EXTENDS Naturals
CONSTANT Max
VARIABLE x

Init == x = 0
Next == /\ x < Max
        /\ x' = x + 1
Spec == Init /\ [][Next]_x

Bounded == x < 3
====
```

`Counter.cfg`:

```text
SPECIFICATION Spec
CONSTANT Max = 5
INVARIANT Bounded
```

Check the model:

```bash
tlc-rs tlc -config Counter.cfg Counter.tla
```

Abridged output (the process exits with code 12, a safety violation, as Java TLC does):

```text
Invariant Bounded is violated.
The behavior up to this point is:
1: <Initial predicate>
x = 0

2: <Next line 7, col 9 to line 8, col 21 of module Counter>
x = 1

...

4: <Next line 7, col 9 to line 8, col 21 of module Counter>
x = 3

4 states generated, 4 distinct states found, 0 states left on queue.
```

### TLC Options

| Option | Description |
|---|---|
| `-config FILE` | Configuration file (default: `SPEC.cfg`) |
| `-workers N` | Number of worker threads (default: 1; `auto` currently means 1) |
| `-deadlock` | **Disable** deadlock checking |
| `-continue` | Continue after an invariant violation |
| `-inv EXPR` | Check an additional invariant |
| `-view` | Apply `VIEW` when printing states |
| `-lncheck MODE` | Liveness checking mode, for example `default` or `final` |
| `-fp N` | Index of the fingerprint polynomial (default: 0) |
| `-seed N` | Seed for random operators (default: 0) |
| `-maxSetSize N` | Maximum size of an enumerated set (default: 1000000) |
| `-nowarning` | Suppress warnings |
| `-tool` | Emit machine-readable, tool-mode output |
| `-metadir DIR` | Accepted for compatibility with Java TLC |
| `-noGenerateSpecTE` | Accepted for compatibility with Java TLC |

Java TLC picks a random fingerprint index and seed by default, whereas `tlc-rs` defaults to 0 for both.

A parallel search (`-workers` greater than 1) reports the same state counts and depth as a single-worker one.
It applies to searches without liveness checking. If it meets a violation, an error or `Print` output, the
sequential search takes over to produce the message and trace. Out-degree statistics can vary between runs.

### Module Search Path

Modules are resolved in this order:

1. The directory of the specification (`tlc`) or the current working directory (`sany`)
2. The embedded standard modules
3. Directories given with `--lib`, in order

`--lib` must come before the `tlc` or `sany` subcommand. For example, to use Community Modules:

```bash
tlc-rs --lib path/to/CommunityModules/modules tlc MySpec.tla
```

## Project Structure

```text
crates/
  tla-sany/     Lexer, parser, module loading, semantic analysis, level checking
  tlc-core/     Values, .cfg parsing, spec processing, evaluator, built-in modules, messages
  tlc-check/    Breadth-first model checker, fingerprint set, traces, liveness
  tlc-cli/      The tlc-rs binary
docs/           Java-to-Rust source map
harness/        Differential test harness and Java golden outputs
tools/          Benchmarking and profiling scripts
loop/           Procedures, task lists and notes for the AI development loop
reference/      Pinned upstream sources (git submodules) and generated Java jars
```

[`docs/JAVA_MAP.md`](docs/JAVA_MAP.md) maps each Java source file to its Rust counterpart.

## Development

### Unit Tests

```bash
cargo test
```

### Differential Testing Against Java

The harness runs `tlc-rs` on the whole corpus and compares the results with stored outputs of Java TLC and
SANY 1.8.0 (see [`harness/SCHEMA.md`](harness/SCHEMA.md) for the compared fields).

Additional prerequisites: Python 3, Java (Java 25 is used for development) and the
[GitHub CLI](https://cli.github.com/) to download the reference jars.

```bash
python harness/setup.py                 # fetch submodules and jars, verify the environment
python harness/check.py --quick         # smoke test, about 1 minute
python harness/check.py --gate          # full run; fails on any regression
```

Other useful commands:

```bash
python harness/check.py --kind parse                  # SANY corpus only
python harness/check.py --kind check                  # TLC models only
python harness/check.py --filter ewd998               # models whose id contains a substring
python harness/check.py --id <id> --verbose           # side-by-side Java and Rust results
python harness/check.py --heavy                       # include the long-running models
python harness/oracle.py tlc tmp/x/S.tla --diff       # compare both tools on your own spec
```

The corpus has 1140 SANY modules and 384 TLC models. Java runs in deterministic mode
(`-workers 1 -fp 0 -seed 1`), with TLC's execution statistics turned off.

| Level | Applies to | Passes when |
|---|---|---|
| `syntax` | modules | Parse-only exit code, error kind and parsed files match |
| `parse` | modules | Exit code, error kind and module processing order match |
| `parse_msg` | modules | `parse` passes and the error text matches |
| `front` | models | Same outcome up to the computation of initial states |
| `init` | models | Same number of distinct initial states |
| `verdict` | models | Same exit code, error, violated property, state counts and counterexample length |
| `trace` | models | Identical counterexample, action labels, error texts, printed output and statistics |
| `perf` | models | `verdict` passes and Rust time is at most 1.1 × Java time + 50 ms (not gated) |

To regenerate the golden outputs (only needed if the corpus definition changes):

```bash
python harness/corpus.py
python harness/gen_golden.py --kind parse -j 8 --force     # about 2 minutes
python harness/gen_golden.py --kind check -j 3 --force     # much longer, up to 600 s per model
```

### Benchmarking and Profiling

A performance change is accepted only if the old and new builds produce identical results. `tools/ab.py` runs
the two builds interleaved and compares both timing and output.

```bash
python tools/ab.py snapshot                      # build HEAD and keep it as the base
python tools/ab.py compare --set full --reps 2   # base vs target/release
python tools/ab.py time --set full               # current build vs Java
python tools/prof.py <check-id>                  # sampling profile (see tools/README.md)
```

## AI-Assisted Development Loop

This repository is also an experiment in loop engineering: AI sessions work iteratively, one small task at a
time, with the harness as the judge. Claude Opus built the environment, Claude Sonnet did the porting and most
of the performance work, and Claude Opus did later performance passes. The session log is in
[`loop/PROGRESS.md`](loop/PROGRESS.md). The rules each session follows are in [`CLAUDE.md`](CLAUDE.md) and
[`loop/PROMPT.md`](loop/PROMPT.md).

The loop tooling below runs Claude Haiku by default.

**Headless driver** (recommended). Each iteration starts a session with a fresh context:

```powershell
pwsh -File loop/run-loop.ps1                      # Haiku, up to 100 iterations, 45 minutes each
pwsh -File loop/run-loop.ps1 -MaxIterations 10 -IterationTimeoutMin 30 -MaxBudgetUsdPerIter 2
New-Item loop/STOP                                # stop after the current iteration
```

After each iteration, the driver:

1. Reverts changes to protected files (the harness, prompts, rules, driver and settings) and restores the
   baseline in `harness/results/best.json`.
2. Commits any remaining changes.
3. Re-runs the full gate. If it passes, the new baseline is committed. On a build failure or regression, the
   work is saved to a `rejected/iter-NNN` branch, `HEAD` is reset and the reason is written to
   `loop/LAST_REJECTED.md` for the next iteration.
4. Resets the `reference/*` submodules to their pinned commits, discarding local edits and untracked files.

It stops after four consecutive iterations without changes under `crates/`. Logs are written to `loop/logs/`.

**Interactive session.** Context accumulates over iterations, and nothing reverts regressions automatically,
so run the gate yourself:

```powershell
claude --model haiku --settings loop/haiku-settings.json
> /loop read loop/PROMPT.md and perform one iteration following that procedure
```

**Monitoring progress:**

```powershell
python harness/check.py --no-build                # current scoreboard
Get-Content harness/results/history.csv           # score history
Get-Content loop/PROGRESS.md -Tail 30             # work log
```

## Contributing

Contributions should follow these rules:

- **Port, don't invent.** When behavior differs from Java, read the corresponding Java code and mirror its
  logic.
- **No special cases.** Do not hard-code answers, depend on file or model names, or read golden outputs from
  Rust code.
- **No regressions.** `cargo test` and `python harness/check.py --gate` must pass before committing.
- **Pure Rust only.** Discuss new dependencies before adding them.
- **Leave `harness/` and `reference/` untouched.**
- **No panics on user input.** Return errors that map to the appropriate TLC or SANY messages.
- Format with `cargo fmt`, and add unit tests for ported code.

## Acknowledgments

`tlc-rs` is a port of the [TLA+ tools](https://github.com/tlaplus/tlaplus). Testing relies on
[TLA+ Examples](https://github.com/tlaplus/Examples),
[Community Modules](https://github.com/tlaplus/CommunityModules),
[TLAPM](https://github.com/tlaplus/tlapm) and [Apalache](https://github.com/apalache-mc/apalache).

## License

`tlc-rs` is licensed under the [MIT License](LICENSE), the same license as the
[TLA+ tools](https://github.com/tlaplus/tlaplus/blob/master/LICENSE) it is ported from. The original copyright
notices are retained, including those that cover the TLA+ standard modules in `crates/tla-sany/lib/`.

The projects under `reference/` are separate git submodules and remain subject to their own licenses.
