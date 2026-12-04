# TLA+ Rust 포트 비교 벤치마크 (메모리 상한 적용 · 성능 및 정확도 평가)

`tlc-rs`(Issue #5 최적화 적용 전 `v0.0.1`/`d2cbc14` 및 적용 후 `HEAD` `401da57`/`290e366`)와 **Java TLC 1.8.0**, 그리고 공개된 주요 Rust 기반 TLA+ 모델 체커(**`mattzcarey/everystate`**, **`tlaplus-x/tlx`**, **`fabracht/tla-rs`**)를 동일 하드웨어(Windows 11 네이티브 + WSL2 Ubuntu Linux)에서 **명시적 메모리 상한 가드레일** 아래 성능·메모리·정확도(364개 코퍼스) 관점으로 비교 측정한 문서입니다.

---

## 1. 비교 대상 및 측정 환경 · 메모리 상한 정책

### 1.1 비교 대상 및 바이너리 크기

| 도구 | 저장소 / 버전 | 아키텍처 특징 | 테스트 플랫폼 | 바이너리 크기 (strip 기준) |
|---|---|---|---|---|
| **Java TLC 1.8.0** | `tlaplus/tlaplus` v1.8.0 (`OpenJDK 25.0.4.1`) | JVM + SANY + TLC (`-XX:+UseParallelGC`) | Windows, WSL2 | `tla2tools.jar` + JVM |
| **`tlc-rs` (`v0.0.1`)** | Issue #5 이전 기준선 (`d2cbc14`) | AST/IR 인터프리터, Windows 전용 `FastAlloc` | Windows, WSL2 | 2.66 MiB (`2,793,392 B`, Linux) |
| **`tlc-rs` (`HEAD`)** | Issue #5 반영 후 (`401da57`/`290e366`) | Unix `FastAlloc`, `Node <=32B`, lock-free `AtomicFpTable`, `CheckPlan`, `DomPool`, 워커별 `dep_memo_limit` | Windows (`gnu`), WSL2 (`linux-musl`, 비-PGO) | **2.90 MiB** (Win `3,043,328 B`), **3.06 MiB** (`musl`, `3,209,520 B`) |
| **`everystate`** | `mattzcarey/everystate` `v0.4.6` | Rust 기반 TLC 호환 모델 체커 (TLC CLI 및 `-tool` 출력 지원) | Windows, WSL2 | 3.11 MiB (Win), 3.92 MiB (Linux) |
| **`tlx`** | `tlaplus-x/tlx` `v0.2.0` | Cranelift JIT + 백그라운드 `gcc -O2` 네이티브 코드젠 + 평탄화 상태 레이아웃 + 인터프리터 폴백 (`-tlc` 모드) | WSL2 (Windows 릴리스 미제공) | **180.3 MiB** (`189,099,528 B`, Cranelift 포함) |
| **`fabracht/tla-rs`** | `fabracht/tla-rs` `v0.24.11` (`tla-checker`) | 대화형 TUI · WASM · MCP 중심 Rust 체커 (`--symbolic-integers`) | Windows | 3.81 MiB (`3,990,528 B`) |

> **참고 (`tlc-rs` Linux 빌드 조건):** WSL2용 `tlc-rs (HEAD)` 측정은 Windows 호스트에서 `x86_64-unknown-linux-musl` + `rust-lld`로 정적 크로스 컴파일한 **비-PGO(non-PGO)** 바이너리입니다. Linux CI의 2단계 LLVM PGO가 적용되는 `glibc` 릴리스 빌드는 이보다 추가 향상이 기대됩니다.

### 1.2 측정 방법론 및 메모리 상한 가드레일

모든 실험은 stdout/stderr를 임시 파일로 리다이렉션해 파이프 데드락을 방지하고, 독립된 임시 `-metadir`을 사용해 단독 순차(성능 벤치마크) 또는 제한된 동시성(`-j 4`, 364개 정확도 스윕)으로 실행했습니다.

| 실험군 | 환경 | 메모리 상한 및 모니터링 방식 | 타임아웃 | 비고 |
|---|---|---|---|---|
| **성능 벤치마크 (15종 1W + 4종 4W/8W)** | Windows 11 네이티브 | **6 GB** (`fabracht`는 **2 GB**), `GetProcessMemoryInfo` 50 ms 폴링 (`max(WorkingSet, PagefileUsage)`; Java는 `WorkingSetSize`, `-Xmx6g`) | 60 s (`fabracht` 20 s) | 5초 미만 실행은 2회 반복 최솟값, Peak RSS 기록 |
| **성능 벤치마크 (15종 1W + 4종 4W/8W)** | WSL2 Ubuntu (`6.18.58.1`, glibc 2.39) | **6 GB** (`/proc/<pid>/status` `VmRSS` 20 ms 폴링 초과 시 `SIGKILL` + `wait4` `ru_maxrss`) | 60 s | `tlx`는 cold 캐시 / warm 캐시 분리 측정 (8W/4W는 공유 warm 캐시) |
| **364개 정확도 스윕 (`everystate`, `fabracht`)** | Windows 11 (`-j 4`) | `everystate` **2 GB** / `fabracht` **1.5 GB** (`GetProcessMemoryInfo` 50 ms 폴링) | `everystate` 30 s / `fabracht` 15 s | `harness/corpus.json` 364개 스코어링 모델 (`ex/*` 150 + `tt/*` 214) |
| **364개 정확도 스윕 (`tlx`)** | WSL2 Ubuntu (`-j 4`) | `tlx` **2 GB** (`/proc/<pid>/status` `VmRSS` 20 ms 폴링) | 30 s | `-I`로 `CommunityModules` 및 `tla-library` 전달 |

---

## 2. 종합 요약 (1-Worker 성능 · 메모리 · 364개 정확도)

### 2.1 성능 & 메모리 요약 (15종 FULL 벤치마크, 1-Worker)

| 환경 | 도구 | 정확도 (`OK`/15) | 공통 14종 총 시간 | 공통 14종 기하평균 (vs Java) | 기하평균 (vs `tlc-rs` HEAD) | Peak RSS 중앙값 / 최대 |
|---|---|---:|---:|---:|---:|---:|
| **Windows** | Java TLC 1.8.0 | **15 / 15** | 150.94 s | 1.00× | 0.33× | 1,357.4 MB / 2,260.5 MB |
| **Windows** | `tlc-rs` (`v0.0.1`) | **15 / 15** | 59.05 s *(15종 60.37 s)* | 2.77× *(15종 2.80×)* | — | 95.7 MB / 543.3 MB |
| **Windows** | **`tlc-rs` (`HEAD`)** | **15 / 15** | **55.76 s** *(15종 **57.08 s**)* | **2.99×** *(15종 **3.01×**)* | **1.00×** | 58.0 MB / 320.3 MB |
| **Windows** | `everystate` v0.4.6 | 14 / 15 *(SpanTreeRandom 불일치)* | 70.72 s | 2.78× | 0.93× | **35.0 MB** / **127.1 MB** |
| **Windows** | `fabracht/tla-rs` v0.24.11 | 2 / 15 *(12 err, 1 timeout)* | — *(2종 12.15 s)* | 0.69× *(2종)* | 0.15× *(2종)* | — |
| **WSL2** | Java TLC 1.8.0 | **15 / 15** | 169.03 s | 1.00× | 0.32× | 2,175.6 MB / 2,365.7 MB |
| **WSL2** | `tlc-rs` (`v0.0.1`) | **15 / 15** | 72.69 s *(15종 74.12 s)* | 2.60× *(15종 2.65×)* | — | 111.2 MB / 651.4 MB |
| **WSL2** | **`tlc-rs` (`HEAD`, `musl`)** | **15 / 15** | **62.83 s** *(15종 **64.16 s**)* | **3.16×** *(15종 **3.21×**)* | **1.00×** | 52.8 MB / 314.7 MB |
| **WSL2** | **`tlx` v0.2.0** (`-seed 1`) | **15 / 15** | **25.16 s** *(15종 **25.37 s**)* | **9.47×** *(15종 **10.13×**)* | **3.16×** *(14종 3.00×)* | 144.2 MB / 259.6 MB |
| **WSL2** | `everystate` v0.4.6 | 14 / 15 *(SpanTreeRandom 불일치)* | 71.25 s | 3.31× | 1.05× | **37.8 MB** / **117.2 MB** |

> **핵심 요약:** Issue #5 최적화 이후 **`tlc-rs` (`HEAD`)**는 Windows·WSL2 양쪽 모두 **최대 Peak RSS가 315–320 MB 이하**(Java 대비 **~86% 절감**)로 내려왔고, WSL2 1-Worker 총 실행 시간이 `everystate`보다 **9.9% 더 빠르며**(62.83 s vs 71.25 s), 8-Worker 병렬 탐색(`EWD998Small`, `MCbtree`)에서는 속도와 메모리 모두 `everystate`를 앞섭니다. `tlx`는 Cranelift JIT + 평탄화 레이아웃으로 1-Worker 기준 `tlc-rs` 대비 **3.16×** 더 빠르지만(`MCKVsnap` 제외), 180 MB 바이너리 크기와 Windows 미지원·일부 TLC 테스트 불일치 트레이드오프가 있습니다.

---

## 3. 364개 모델 정확도 및 호환성 평가 (메모리 상한 적용)

`harness/corpus.json`의 Java TLC 1.8.0 골든 검증 세트 **364개 모델**(`ex/*` 실제 예제 150개 + `tt/*` TLC 회귀/엣지 테스트 214개; 그중 `pass` 217 + `violation_*` 102 = **319개 정상/위반 모델**, 나머지 45개는 의도적 에러/파싱실패 모델) 전체를 메모리 상한과 함께 평가했습니다.

### 3.1 전체 정확도 분류표

| 도구 | 메모리 상한 / 제한시간 | **정확 일치 (`exact_verdict`)** | `ex/*` (150) | `tt/*` (214) | `pass+violation` (319) | `verdict_only` *(에러종류/상태수 차이)* | **`wrong_verdict` *(오판/누락)*** | `tool_error` *(미지원/파싱실패)* | `OOM` *(상한 초과)* | `Timeout` |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **`tlc-rs` (`HEAD`)** | `--gate` 기준 | **364 / 364 (100.0%)** | **150 / 150** | **214 / 214** | **319 / 319** | 0 | **0** | 0 | 0 | 0 |
| **`tlx` v0.2.0** | 2 GB RSS / 30 s | **329 / 364 (90.4%)** | **150 / 150** | 179 / 214 | 308 / 319 | 17 | **16** | 1 | 0 | 1 |
| **`everystate` v0.4.6** | 2 GB / 30 s | **321 / 364 (88.2%)** | 147 / 150 | 174 / 214 | 304 / 319 | 31 | **7** | 3 | 0 | 2 |
| **`fabracht/tla-rs`** | 1.5 GB / 15 s | **121 / 364 (33.2%)** | 53 / 150 | 68 / 214 | 121 / 319 | 43 | **18** | 177 | **2** | 3 |

*(주: `tlc-rs`는 `harness/check.py --gate`에서 반례 trace의 액션 라벨·상태 문자열·출력 메시지까지 비교해 364/364 완전 일치하며, SANY 1,140개 구문 분석도 `syntax 1140/1140`, `parse 1132/1140`을 기록합니다.)*

### 3.2 도구별 불일치 · 오판 · 실패 원인 상세 분석

1. **`tlc-rs` (`HEAD`) — `364 / 364` (Windows 100%,trace 레벨 일치)**
   - SANY·TLC 1.8.0의 의미론·오류 코드·PRNG(`-seed`)·반례 trace 순서까지 그대로 포팅해 364/364 전부 동일합니다.

2. **`tlx` v0.2.0 — `329 / 364` (`ex/*` 150/150 완전 일치, `tt/*` 179/214)**
   - **`-seed 1` 전달 시 `ex/SpanningTree/SpanTreeRandom` 포함 `ex/*` 150개 전수 일치:** `RandomElement` 시드가 Java와 호환되어 `18,951`개 distinct 상태를 정확히 재현했습니다(`0.202 s`, `73.3 MB`).
   - **16건 `wrong_verdict` 내역(모두 `tt/*` 테스트):**
     - **9건 `\cdot` 액션 합성 테스트** (`tt/ActionComposition*`, `tt/CdotWithContext*`, `tt/ChainedCdotsTest`): Java TLC 1.8.0은 `\cdot` 평가 미지원(`failure_spec_eval`)으로 중단하지만 `tlx`는 이를 확장 구현해 통과(`pass`) 또는 위반으로 판정합니다.
     - **3건 `-continue` 종료 코드 테스트** (`tt/ContinueTest`, `tt/DoInitFunctorInvariantContinueTest`, `tt/DistributedDoInitFunctorInvariantContinueTest`): 불변식 위반을 끝까지 탐색하는 `-continue` 실행에서 Java TLC 1.8.0은 exit `0`을 반환하는 반면 `tlx`/`everystate`/`fabracht` 모두 exit `12`를 반환합니다.
     - **4건 기타 `tt/*` 차이:** Java `.class` 사용자 모듈 오버라이드 테스트(`tt/UserModuleOverrideTest`), `ASSUME` 검증 2건(`tt/KSubsetAssumeTest`, `tt/ValueSemanticsAssumeTest` — Java 위반 탐지 vs `tlx` `pass`), `tt/Github696Test`.
   - **17건 `verdict_only`:** 오류 분류 코드 차이 12건(`error`/`failure_spec_eval` 등), 상태 수·trace 경로 차이 5건(`pass_count_diff` 3, `diff_trace` 2).
   - **타임아웃 1건 (`tt/BugzillaBug279Test`), 파싱/시맨틱 에러 1건, OOM 0건.** (총 실행 시간 84.50 s, 최대 RSS `1,015.5 MB`, 중앙값 `47.9 MB`)

3. **`everystate` v0.4.6 — `321 / 364` (`ex/*` 147/150, `tt/*` 174/214)**
   - **`ex/*` 3건 비일치:**
     - `ex/SpanningTree/SpanTreeRandom`: `-seed 1`을 전달해도 PRNG 구현이 달라 `65,396`개 상태를 탐색(Java/tlc-rs/tlx는 `18,951`개) → `verdict_only`.
     - `ex/dag-consensus/TLCSailfish1`, `ex/ewd998/EWD998PCal`: **30초 타임아웃 2건.**
   - **7건 `wrong_verdict` (`tt/*`):** `-continue` 종료 코드 차이 3건 + `UserModuleOverrideTest` + `tt/Github687specDTest`(config 오류인데 `pass`), `tt/InitialLivenessEvaluationErrorTest`, `tt/ModuleSemanticsAssumeTest`(`ASSUME` 위반 누락).
   - **3건 `tool_error` (`tt/*`):** `tt/Github461Test`, `tt/NormalizationLivenessTest`, `tt/NormalizationTLCSetTest`.
   - **31건 `verdict_only`:** 오류 코드 차이(`failure_spec_eval` vs `error` 등 22건), Liveness/Safety trace 및 상태 수 차이 9건. (총 실행 시간 202.34 s, 최대 RSS `975.8 MB`, 중앙값 `15.5 MB`)

4. **`fabracht/tla-rs` v0.24.11 — `121 / 364` (`ex/*` 53/150, `tt/*` 68/214)**
   - **177건 `tool_error`:** 표준/커뮤니티 모듈 미지원(`missing_module` 61건 — `TLAPS`, `UndirectedGraphs`, `NaturalsInduction` 등), 파서/문법 미지원(`cli_or_parse_error` / `parse_error` — `THEOREM`, 일부 연산자), `[A]_v` 박싱 액션/초기 상태식 제약 등.
   - **18건 `wrong_verdict` (`tt/*`):** `-continue` 3건 외에 평가 예외(`EmptySubsetEqTest`, `EvaluatingValueTest`, `FingerprintExceptionHangTest`)나 config 오류를 invariant/liveness 위반으로 오판하거나, Liveness 위반을 놓친 사례(`missed_violation(violation_liveness)` 3건).
   - **2건 메모리 상한 강제 종료(`OOM`, 1.5 GB 초과):** `ex/MultiPaxos-SMR/MultiPaxos_MC_small`, `tt/Github1389ViolatedTest` (`max_rss = 1,511.4 MB`). *(참고: `--symbolic-integers` 플래그가 없으면 `Int` 함수 집합을 전부 실체화하려다 훨씬 많은 모델이 초당 ~2.4 GB 할당 후 OOM으로 종료됨.)*
   - **3건 타임아웃 (15 s):** `MCLamportMutex`, `Paxos`, `AssignmentInitExpensiveTest`.

---

## 4. Windows 11 네이티브 성능 및 메모리 비교 (6 GB 상한)

### 4.1 1-Worker 모델별 결과 (15종 FULL 세트)

| 모델 | Java TLC 1.8.0 | `tlc-rs` (`HEAD`) | `everystate` v0.4.6 | `fabracht/tla-rs` *(2 GB cap)* |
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
| **14종 공통 합계 / 기하평균** | **150.94 s** (1.00×) | **55.76 s** (**2.99×**) | 70.72 s (2.78×) | — |

### 4.2 Windows 멀티워커 스케일링 (4W / 8W) 및 Issue #5 전후 개선

| 모델 | 워커 | Java TLC | `tlc-rs` (`v0.0.1`) | **`tlc-rs` (`HEAD`)** | Issue #5 개선 (`v0.0.1 -> HEAD`) | `everystate` v0.4.6 |
|---|---:|---:|---:|---:|---|---:|
| `EWD998Small` | 4W | 7.664 s (2,334.7 MB) | 6.757 s (409.5 MB) | **5.369 s** (217.2 MB) | **1.26× 가속 / -47.0% RSS** | 6.808 s (181.4 MB) |
| `EWD998Small` | 8W | 5.316 s (2,381.1 MB) | 3.994 s (747.5 MB) | **3.134 s** (**219.8 MB**) | **1.27× 가속 / -70.6% RSS** | 3.988 s (228.6 MB) |
| `MCLamportMutex` | 4W | 4.293 s (2,316.6 MB) | 3.185 s (152.3 MB) | 2.681 s (**52.5 MB**) | **1.19× 가속 / -65.5% RSS** | **2.479 s** (125.6 MB) |
| `MCLamportMutex` | 8W | 3.703 s (2,309.4 MB) | 1.825 s (65.9 MB) | 1.777 s (**55.2 MB**) | **1.03× / -16.2% RSS** | **1.471 s** (171.6 MB) |
| `MCbtree` | 4W | 8.120 s (2,227.6 MB) | 3.283 s (650.6 MB) | **2.178 s** (96.4 MB) | **1.51× 가속 / -85.2% RSS** | 3.082 s (**95.2 MB**) |
| `MCbtree` | 8W | 5.473 s (2,260.5 MB) | 1.924 s (680.0 MB) | **1.425 s** (**99.9 MB**) | **1.35× 가속 / -85.3% RSS** | 1.824 s (134.7 MB) |
| `SimpleRegular` | 4W | 1.724 s (1,267.6 MB) | 0.919 s (51.4 MB) | **0.819 s** (**39.7 MB**) | **1.12× 가속 / -22.8% RSS** | **0.818 s** (137.0 MB) |
| `SimpleRegular` | 8W | 1.575 s (1,269.8 MB) | 0.668 s (57.1 MB) | 0.667 s (**42.3 MB**) | -25.9% RSS | **0.516 s** (191.8 MB) |

---

## 5. WSL2 Ubuntu Linux 성능 및 메모리 비교 (6 GB 상한)

### 5.1 1-Worker 모델별 결과 (`tlx` cold/warm 포함)

| 모델 | Java TLC 1.8.0 | `tlc-rs` (`HEAD`, `musl`) | `tlx` v0.2.0 *(cold / warm, -seed 1)* | `everystate` v0.4.6 |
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
| **14종 공통 합계 / 기하평균** | 169.03 s (1.00×) | **62.83 s** (**3.16×**) | **25.16 s** (**9.47×**) | 71.25 s (3.31×) |

- **`tlx`의 Cold vs Warm 차이:** 15종 전체 합계가 cold `25.80 s` / warm `25.87 s`로 거의 차이가 없습니다. Cranelift JIT로 즉시 실행한 뒤 백그라운드 `gcc -O2` 컴파일을 비동기로 수행하기 때문입니다. 단, `MCKVsnap`(`4.62 s` vs `tlc-rs` `3.21 s`)이나 `SlidingPuzzles`(`2.00 s` vs `tlc-rs` `1.21 s`)처럼 대칭 정규화(`SYMMETRY`)·가변 구조로 레이아웃 컴파일 이점이 작은 모델에서는 `tlc-rs`가 더 빠릅니다.

### 5.2 WSL2 멀티워커 스케일링 (4W / 8W) 및 Issue #5 개선 효과

| 모델 | 워커 | Java TLC | `tlc-rs` (`v0.0.1`) | **`tlc-rs` (`HEAD`, `musl`)** | Issue #5 개선 (`v0.0.1 -> HEAD`) | `tlx` v0.2.0 | `everystate` v0.4.6 |
|---|---:|---:|---:|---:|---|---:|---:|
| `EWD998Small` | 4W | 11.601 s (2,445.8 MB) | 9.104 s (495.6 MB) | 6.053 s (212.1 MB) | **1.50× 가속 / -57.2% RSS** | **2.239 s** (**197.1 MB**) | 7.282 s (206.8 MB) |
| `EWD998Small` | 8W | 18.622 s (2,385.2 MB) | 5.658 s (894.0 MB) | 3.674 s (**207.1 MB**) | **1.54× 가속 / -76.8% RSS** | **1.332 s** (214.1 MB) | 4.197 s (268.1 MB) |
| `MCLamportMutex` | 4W | 5.737 s (2,333.0 MB) | 3.651 s (68.2 MB) | 2.965 s (**45.4 MB**) | **1.23× 가속 / -33.4% RSS** | **1.090 s** (161.8 MB) | 2.581 s (143.0 MB) |
| `MCLamportMutex` | 8W | 9.475 s (2,361.3 MB) | 2.179 s (69.5 MB) | 1.796 s (**47.3 MB**) | **1.21× 가속 / -31.9% RSS** | **0.606 s** (208.3 MB) | 1.533 s (209.5 MB) |
| `MCbtree` | 4W | 8.883 s (2,293.9 MB) | 4.176 s (753.9 MB) | 2.400 s (**89.6 MB**) | **1.74× 가속 / -88.1% RSS** | **0.989 s** (225.1 MB) | 3.065 s (113.1 MB) |
| `MCbtree` | 8W | 6.141 s (2,298.4 MB) | 2.524 s (774.1 MB) | 1.513 s (**93.3 MB**) | **1.67× 가속 / -87.9% RSS** | **0.748 s** (244.3 MB) | 1.816 s (162.0 MB) |
| `SimpleRegular` | 4W | 2.824 s (1,261.4 MB) | 0.908 s (45.3 MB) | 0.847 s (**34.5 MB**) | **1.07× / -23.8% RSS** | **0.222 s** (81.6 MB) | 0.787 s (155.8 MB) |
| `SimpleRegular` | 8W | 4.257 s (1,269.5 MB) | 0.625 s (49.3 MB) | 0.606 s (**38.5 MB**) | **1.03× / -21.9% RSS** | **0.162 s** (95.1 MB) | 0.505 s (233.4 MB) |

> **Issue #5 Linux 개선 효과:**
> - **1-Worker (15종):** 총 실행 시간 `74.12 s -> 64.16 s` (기하평균 **1.164× 가속**), Peak RSS 중앙값 `111.2 -> 52.8 MB`, 최대 RSS `651.4 -> 314.7 MB` (**-51.7%**). Unix `FastAlloc`, `Node <=32B`, `H4`/`H21`/`H27`과 BFS `Rec` 메모리 축소가 주효했습니다.
> - **8-Worker:** `EWD998Small` **1.54× 가속 · -76.8% RSS**(`894.0 -> 207.1 MB`), `MCbtree` **1.67× 가속 · -87.9% RSS**(`774.1 -> 93.3 MB`). lock-free `AtomicFpTable`, `CheckPlan`·라벨 캐시·`&SpecObj` 공유, `DomPool` 도메인 인터닝, 워커 수 연동 `dep_memo_limit` 덕분에 워커 수가 늘어도 Peak RSS가 **~207 MB 수준에서 고정**되며, 8W에서는 `tlx`(`214.1 MB`, `244.3 MB`)나 `everystate`(`268.1 MB`, `162.0 MB`)보다도 낮은 메모리를 사용합니다.

---

## 6. 기능 · 아키텍처 비교 및 결론

| 항목 | Java TLC 1.8.0 | `tlc-rs` (`HEAD`) | `everystate` v0.4.6 | `tlx` v0.2.0 | `fabracht/tla-rs` v0.24.11 |
|---|---|---|---|---|---|
| **핵심 실행 모델** | JVM 바이트코드 인터프리터 | AST/IR 인터프리터 + 증분 `CheckPlan` + PGO | AST/IR 인터프리터 + 자체 컴팩션 | Cranelift JIT + `gcc -O2` + 평탄화 레이아웃 | 트리 워킹 인터프리터 |
| **Java TLC 364모델 일치도** | 기준 (`100%`) | **364 / 364 (100%, trace 포함)** | 321 / 364 (`ex/*` 147/150) | 329 / 364 (`ex/*` 150/150) | 121 / 364 (`ex/*` 53/150) |
| **Liveness / Temporal 검증** | 완전 지원 | 완전 지원 (`--gate` 통과) | 지원 (`TLCSailfish1` 등 일부 타임아웃) | 지원 (`ex/*` 150/150 통과) | 제한적 (`--check-liveness`) |
| **SYMMETRY / VIEW / CommunityModules** | 완전 지원 | 완전 지원 (`--lib`) | 일부 지원 (`-I` 미지원, `-seed` PRNG 상이) | 완전 지원 (`-I`, `-seed` 호환) | 일부만 지원 |
| **외부 런타임/컴파일러 의존** | JRE 필요 | **없음 (순수 Rust `std`)** | 있음 (외부 Rust 크레이트 다수) | 있음 (`gcc` 선택/내장 Cranelift) | 있음 (외부 Rust 크레이트 다수) |
| **지원 OS** | Windows / Linux / macOS | Windows / Linux / macOS | Windows / Linux / macOS | Linux / macOS *(Windows 미제공)* | Windows / Linux / macOS / WASM |
| **특화 기능** | TLC 에코시스템 표준 | **2.9–3.1 MB 무의존성 단일 바이너리 + TLC 완전 드롭인 대체** | SQLite 상태 저장(`-store`), trace conformance, `-simulate` | **압도적 raw 처리량 (Java 대비 ~10×)**, checkpoint/disk spill | 대화형 TUI(`-i`), 파라미터 sweep, WASM, MCP |

### 결론

1. **드롭인 호환성과 이식성(Windows/Linux/macOS) 기준 최선: `tlc-rs` (`HEAD`)**
   - Java TLC 1.8.0과 **364/364 완전 일치**(에러 코드, `-tool` 메시지, 반례 trace 포함)를 유지한 유일한 Rust 구현이며, **3 MB 남짓의 순수 `std` 단일 바이너리**로 Windows에서 **3.01×**, WSL2(`musl` 비-PGO)에서 **3.21×** 빠르고 메모리는 Java의 **~1/7 이하**(8W `EWD998Small` 기준 2.39 GB vs **207 MB**)로 실행됩니다.
2. **Linux/macOS 환경의 순수 처리속도 최우선: `tlx` v0.2.0**
   - Cranelift JIT + 평탄화 상태 레이아웃 덕분에 1W/8W 모두 `tlc-rs` 대비 약 **2.5–3.2×**, Java 대비 **~9.5–10×** 빠르고 `ex/*` 150개를 모두 통과합니다. 다만 바이너리가 180 MB로 크고 공식 Windows 바이너리가 없으며, `tt/*` 확장 동작(`\cdot`, `-continue` 종료 코드 등)에서 Java 1.8.0과 차이가 존재합니다.
3. **장기 탐색 · 소형 RSS / Conformance 용도: `everystate` v0.4.6**
   - 1W 메모리 풋프린트 중앙값(`35–38 MB`)이 가장 작고 SQLite 디스크 스토어·trace 적합성 검증 기능을 갖추고 있으나, `SpanTreeRandom` PRNG 불일치·일부 대용량 타임아웃(2건)·8W 메모리 급증(268 MB)이 관찰되었습니다.
4. **교육 · 대화형 TUI / 브라우저(WASM) 탐색: `fabracht/tla-rs` v0.24.11**
   - 인터랙티브 탐색과 WASM 임베딩이 강점이지만, 표준 TLA+ 코퍼스 기준 통과율(121/364)과 메모리 효율 측면에서 TLC 대체제보다는 소형 명세 프로토타이핑 도구에 가깝습니다.

---

## 7. 원본 측정 데이터

재현 및 세부 수치 검증을 위해 원본 JSON 데이터를 함께 저장했습니다:

- [`docs/benchmarks/results_win_v001.json`](benchmarks/results_win_v001.json): Windows 11 네이티브 성능·RSS 원본 데이터 (Issue #5 이전 `v0.0.1`)
- [`docs/benchmarks/results_win_v2.json`](benchmarks/results_win_v2.json): Windows 11 네이티브 성능·RSS 원본 데이터 (Issue #5 이후 `HEAD` + `fabracht` `--symbolic-integers`)
- [`docs/benchmarks/results_wsl_v001.json`](benchmarks/results_wsl_v001.json): WSL2 Linux 성능·RSS 원본 데이터 (Issue #5 이전 `v0.0.1`)
- [`docs/benchmarks/results_wsl_v2.json`](benchmarks/results_wsl_v2.json): WSL2 Linux 성능·RSS 원본 데이터 (Issue #5 이후 `HEAD` `linux-musl` + `tlx` `-seed 1` / cold & warm)
- [`docs/benchmarks/accuracy_win.json`](benchmarks/accuracy_win.json): Windows 364모델 정확도 스윕 원본 (`everystate` 2 GB / 30 s, `fabracht` 1.5 GB / 15 s)
- [`docs/benchmarks/accuracy_wsl.json`](benchmarks/accuracy_wsl.json): WSL2 364모델 정확도 스윕 원본 (`tlx` 2 GB RSS / 30 s, `-seed 1`)
