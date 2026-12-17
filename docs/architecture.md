# Architecture of the formalization

This document states how the repository is organised: the layers, which module owns which
result, what the code depends on outside itself, and what can go wrong. The proved results and
their mapping to the paper are listed in `../README.md`; this document does not repeat them.

## Purpose of the split

Two products share one model:

* **the theorems** — statements over `ℝ` about relays, Preisach operators, loop areas,
  crossovers and multiloops, checked by the Lean kernel;
* **the analysis tool** — `butterfly_cli`, which simulates the same finite operators in `Float`
  and prints numbers that the test tiers compare with the proved closed forms.

The split keeps the theorems free of floating-point reasoning. The `Float` code mirrors the
definitions and is never used to prove anything.

## Product tree

```text
ButterflyCharacterization.lean                 root module: imports every module
ButterflyCharacterization/
├── Domain/
│   ├── Abstractions/
│   │   ├── Operator.lean                      signals, Definitions 2.1–2.4
│   │   ├── Loop.lean                          eq. (1), Definitions 2.5, 2.7, 4.1, 4.3, eqs. (10)–(11)
│   │   └── Ports.lean                         request, report and the three ports
│   ├── Model/
│   │   ├── Relay.lean                         eqs. (2), (3); hysteresis operator; periodicity
│   │   ├── SignedArea.lean                    eq. (1) and branch-level facts for a simple periodic input
│   │   ├── RelayLoop.lean                     Lemma 3.1, Remark 3.2
│   │   ├── RelayPeriod.lean                   every relay over one period, branch gap of one relay
│   │   ├── Preisach.lean                      finite Preisach: hysteresis, area, §III signs
│   │   ├── BranchForm.lean                    operators with a branch form: orbit, crossovers, Definition 2.5
│   │   ├── Branches.lean                      finite branches, Lemma 4.4, Definition 2.5 for finite Preisach
│   │   ├── CosineInput.lean                   the concrete simple periodic input
│   │   ├── Butterfly.lean                     Thm. 3.3 steps, Cor. 3.4 (finite), findings, butterfly witness
│   │   ├── Multiloop.lean                     finite Lemma 4.4 / Thm. 4.7, multiloop witness
│   │   ├── IntegralPreisach.lean              eq. (4); hysteresis operator; area by Fubini
│   │   ├── Theorem33.lean                     branches of (4), area continuous in u_min/u_max, Thm. 3.3
│   │   ├── Theorem33Moments.lean              Thm. 3.3 from the sign of μ and unbounded moments
│   │   ├── Theorem33Witness.lean              a weight meeting every hypothesis of Thm. 3.3
│   │   ├── Corollary34.lean                   Cor. 3.4 for (4); antisymmetric witness
│   │   ├── IntegralMultiloop.lean             integral Lemma 4.4 / Thm. 4.7
│   │   └── IntegralMultiloopWitness.lean      satisfiable integral Thm. 4.7 hypotheses
│   └── Services/
│       └── LoopAnalysisService.lean           Float simulation, closed forms, use case runAnalysis
├── Adapters/
│   ├── Inbound/CliController.lean             argument parsing, butterfly_cli
│   └── Outbound/
│       ├── BuiltinEnsembles.lean              the three named ensembles
│       └── ConsoleTelemetry.lean              report rendering
└── Main.lean                                  `main` of butterfly_cli
tests/
├── support/AxiomAuditCore.lean                axiom audit implementation
├── unit/                                      AxiomAudit.lean, TestStatements.lean, TestService.lean
├── component/TestAdapters.lean                adapters through their ports
├── live/TestCli.lean                          the built CLI as a subprocess
├── e2e/TestParity.lean                        the use case through all ports
└── Main.lean                                  run-time runner
```

## Layers and the direction of dependencies

`Abstractions` holds the definitions and the ports; each module imports Mathlib, another
abstraction module, or nothing (as `Ports.lean` does, since it uses only core `Float`, `List`
and `String`). `Model` imports `Abstractions` and other `Model` modules; it knows no
service, adapter or test. `Services` imports `Ports` only and is written in `Float`, not `ℝ`.
`Adapters` import `Services` or `Ports` and provide the `IO` implementations of the ports.
`Main.lean` is the composition root: it imports the inbound adapter, which in turn imports the
two outbound adapters.

Inside `Model` the imports run in one direction, from definitions to results:

```text
Operator ─ Loop ─ SignedArea ─ RelayLoop ─ Preisach ─ BranchForm ─ Branches ─ Butterfly ─ Multiloop
                                                             └ IntegralPreisach ─ Theorem33 ─ Theorem33Moments ─ Theorem33Witness
                                                                                        └ Corollary34
                                                                                        └ IntegralMultiloop ─ IntegralMultiloopWitness
Relay ─ RelayLoop, RelayPeriod
CosineInput ─ Butterfly, Theorem33
```

## Module responsibilities

| Module | Owns |
|---|---|
| `Abstractions/Operator.lean` | `SignalOperator`, `TimeTransformation`, rate independence, causality, hysteresis operator |
| `Abstractions/Loop.lean` | `signedArea`, `SimplePeriodicInput`, `IsHysteresisLoop`, `loopArea`, clockwise and counterclockwise behaviour, `IsButterflyOperator`, `IsCrossoverPoint`, `IsMultiloopOperator` |
| `Abstractions/Ports.lean` | `RelaySpec`, `EnsembleSpec`, `AnalysisRequest`, `LoopReport`, `LoopAnalysisPort`, `EnsembleSourcePort`, `TelemetryPort` |
| `Model/Relay.lean` | eq. (2) as `ccwRelay`, its four lines, eq. (3), causality, rate independence, periodicity of the relay |
| `Model/SignedArea.lean` | `signedArea_eq_green`, range of a simple periodic input, the last rising and falling switch times, integral over a constant piece |
| `Model/RelayLoop.lean` | Lemma 3.1 and Remark 3.2, with the integrability of the relay output times the input derivative |
| `Model/RelayPeriod.lean` | `relayUp`, `relayDown`, the branch gap of one relay, periodicity from `t₁` |
| `Model/Preisach.lean` | `FinitePreisach`, its output, its loop area, the §III sign results, shifting the period by `T` |
| `Model/BranchForm.lean` | the `BranchForm` structure and the facts that follow from it alone: branches as graphs, orbit, vertical slice, Definition 2.5, crossovers |
| `Model/Branches.lean` | finite branches `yUp`, `yDown`, `omega`, the branch gap, Lemma 4.4, Definition 2.5 from one nonzero band |
| `Model/CosineInput.lean` | `cosineInput` and its minimum and maximum |
| `Model/Butterfly.lean` | the two intermediate-value steps of Thm. 3.3, Cor. 3.4 for finite ensembles, the paper-input counterexample, `twoRelay` |
| `Model/Multiloop.lean` | Thm. 4.7 for a given input and for the cosine input, finite `bandSet`, `twoRelay_isMultiloop` |
| `Model/IntegralPreisach.lean` | `IntegralPreisach`, eq. (4), hysteresis, the closed relay form, the area by Fubini |
| `Model/Theorem33.lean` | integral branches, continuity of the area in the input extremes, `theorem3_3`, `theorem3_3_of_signs` |
| `Model/Theorem33Moments.lean` | `tendsto_integral_of_not_integrable`, the two area limits, `theorem3_3_moments` |
| `Model/Theorem33Witness.lean` | `butterflyWitness` and the proof that it meets every hypothesis of `theorem3_3_moments` |
| `Model/Corollary34.lean` | the reflection `refl`, integral Cor. 3.4, `antisymWitness` |
| `Model/IntegralMultiloop.lean` | integral Lemma 4.4 and Thm. 4.7 |
| `Model/IntegralMultiloopWitness.lean` | the switching-band values `1/2`, `0`, `−1/2` of `antisymWitness` and `antisymWitness_isMultiloop` |
| `Services/LoopAnalysisService.lean` | `input`, `times`, `relayStep`, `relayTrace`, `outputTrace`, `shoelace`, `formulaArea`, `omegaWeight`, `crossoverLevels`, `analyze`, and the use case `runAnalysis` |
| `Adapters/Inbound/CliController.lean` | `parseFloat?`, usage text, exit codes, `runCli` |
| `Adapters/Outbound/BuiltinEnsembles.lean` | `builtinEnsembles` and the `IO` `EnsembleSourcePort` |
| `Adapters/Outbound/ConsoleTelemetry.lean` | `renderReport` and the `IO` `TelemetryPort` |
| `Main.lean` | `main`, which calls `runCli` with the process arguments |

## External dependencies

| Dependency | Version | Used for |
|---|---|---|
| Lean 4 core | `leanprover/lean4:v4.35.0` (`lean-toolchain`) | the language, `Float`, `IO`, metaprogramming for the axiom audit |
| Mathlib | `v4.35.0`, commit `56a0058` (`lake-manifest.json`) | real analysis, measure theory, interval integrals, filters, `Finset` and `Set` facts |
| Lake | 5.0.0, shipped with the toolchain | build, `lake exe cache get`, the four targets in `lakefile.lean` |
| Mathlib dependencies | pinned in `lake-manifest.json` | batteries, aesop, Qq, Cli, plausible, LeanSearchClient, importGraph, proofwidgets |

The CLI needs nothing beyond the Lean runtime and the standard library; there is no network
access, database or service at run time.

## Failure modes

Each row names what goes wrong, how it shows and what catches it.

| Failure | How it shows | Caught by |
|---|---|---|
| A proof is incomplete or uses a new axiom | the offending declaration and its axioms are printed; the build fails | `tests/unit/AxiomAudit.lean`, which rejects any axiom outside `propext`, `Classical.choice`, `Quot.sound` |
| A theorem's statement changes with its proof | the expected message differs; the build fails | the 19 `#guard_msgs` statements in `tests/unit/TestStatements.lean` |
| A definition becomes vacuous (no object satisfies it) | one of the concrete examples stops elaborating | the examples in `tests/unit/TestStatements.lean` and the two witnesses `butterflyWitness_isButterfly`, `antisymWitness_isButterfly`, `antisymWitness_isMultiloop`, `twoRelay_isButterfly` |
| The `Float` analysis disagrees with the theorems | the e2e check prints `FAIL` and the runner exits 1 | `tests/e2e/TestParity.lean`, which compares four cases with the proved areas and requires the simulated error to shrink with more samples |
| The simulation does not converge with samples | the error at 1000 samples exceeds 0.02, or does not fall below the 100-sample error | the same e2e check |
| The CLI rejects valid input, or accepts invalid input | the live check prints `FAIL` | `tests/live/TestCli.lean`, which runs the executable and compares stdout, stderr and exit codes |
| `parseFloat?` receives a form it does not handle | it returns `none` and the CLI prints the usage line and exits 1; forms without an exponent, with a leading `+`, with a trailing `.`, or bare `-` are rejected | `parseFloat?` in `Adapters/Inbound/CliController.lean`; pinned in `tests/unit/TestService.lean` |
| An input range is degenerate or too coarsely sampled | `u_min must be smaller than u_max` or `samples must be at least 4`, exit 1 | `runCli` in `Adapters/Inbound/CliController.lean` |
| A relay never switches under the input | its output stays at the initial state and it contributes no area; a frozen relay also adds no crossover level | by construction in `relayUp`, `relayDown` and `FinitePreisach.switching` |
| A relay's band is exactly hit by the input level | the finite operator keeps the relay in its band (closed `βᵢ ≤ υ ≤ αᵢ`), unlike the strict printed region | `FinitePreisach.omega` and the note in `Model/Branches.lean`; for the integral operator the difference is a null set |
| Mathlib is unavailable or not cached | `lake build` wants to build Mathlib from source and takes hours | run `lake exe cache get` first |
| The toolchain version moves | the Mathlib revision and the compiled artefacts no longer match | `lean-toolchain` and `lake-manifest.json` are committed and pinned |

## Verification gates

| Gate | Command | Expected output |
|---|---|---|
| proofs build | `lake build` | `Build completed successfully` |
| unit tier | `lake build Tests` | `axiom audit: 515 declarations in 25 modules, all standard` |
| component, live, e2e | `lake exe run_tests` | `ALL RUN-TIME TIERS PASSED (component, live, e2e)` |

The counts in the unit tier are properties of the current tree: the audit prints how many
declarations and modules it checked, so the number can be compared with the sources. Lean has
no line-coverage tool; the audit covers every declaration of every module under the
`ButterflyCharacterization` prefix by construction.
