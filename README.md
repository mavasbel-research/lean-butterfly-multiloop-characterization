# lean-butterfly-multiloop-characterization

A Lean 4 / Mathlib formalization of the characterization theorems for butterfly and multiloop
hysteresis behaviour, with an executable finite-Preisach analysis that is checked against the
proved closed forms.

## What this is

The repository proves, in Lean 4 over `ℝ`, the definitions and results of

> M. A. Vasquez-Beltran, B. Jayawardhana, R. Peletier, "On the Characterization of Butterfly
> and Multiloop Hysteresis Behavior", *IEEE Transactions on Automatic Control*, vol. 67,
> no. 7, pp. 3494–3506, July 2022. DOI: [10.1109/TAC.2021.3109533](https://doi.org/10.1109/TAC.2021.3109533)

The theorem statements originate in B. Jayawardhana et al., "Modeling and analysis of butterfly
loops via Preisach operators and its application in a piezoelectric material", *57th IEEE
Conference on Decision and Control*, pp. 6894–6899, 2018, DOI:
[10.1109/CDC.2018.8618659](https://doi.org/10.1109/CDC.2018.8618659). That CDC paper states
them as Propositions 3.1 and 3.2, omits their proofs, and refers to the work that became the
TAC article.

Every theorem below is checked by the Lean kernel. The axiom audit refuses any declaration
that depends on an axiom outside `propext`, `Classical.choice` and `Quot.sound`, so a `sorry`,
an added axiom or `native_decide` fails the build. Statements are pinned verbatim in
`tests/unit/TestStatements.lean`.

## Why it exists

The two papers state the butterfly and multiloop characterization results without complete
proofs, and three of their printed hypotheses do not say what the proofs use. Formalizing the
results forces those hypotheses to be made explicit. The section "Findings about the paper's
text" records the three places where the printed text and the proof differ, and Lean proves the
two correct statements.

## What is proved

| Paper | Lean | Status |
|---|---|---|
| Def. 2.1 time transformation | `TimeTransformation` | as in the paper |
| Def. 2.2–2.4 rate independence, causality, hysteresis operator | `IsRateIndependent`, `IsCausal`, `IsHysteresisOperator` | as in the paper, for all inputs `ℝ → ℝ` (paper: AC) |
| eq. (2) counterclockwise relay, `α > β` | `ccwRelay`; `ccwRelay_of_gt`, `ccwRelay_of_lt`, `ccwRelay_memory`, `ccwRelay_zero`, `ccwRelay_left_limit` | proved |
| relay is a hysteresis operator | `ccwRelay_causal`, `ccwRelay_rateIndependent`, `ccwRelay_hysteresis` | proved |
| eq. (3) clockwise relay | `cwRelay := −ccwRelay` | as §II-B states |
| eq. (1) signed area | `signedArea u y t₁ t₂ := −∫ y u̇`; `signedArea_eq_green` | proved for closed `C¹` curves |
| Def. 2.5 hysteresis loop, Def. 2.7 butterfly operator | `IsHysteresisLoop`, `IsButterflyOperator` | as in the paper, plus `t_p ≤ t₁` |
| Def. 4.1 crossover point, eqs. (10)–(11) | `IsCrossoverPoint`, `ascending`, `descending` | as in the paper |
| Def. 4.3 multiloop operator | `IsMultiloopOperator` via `connectedComponentIn` | as in the paper |
| Lemma 3.1 | `lemma3_1` | proved for `C¹` inputs, period `[t₁, t₁+T]` with `t₁ ≥ T` |
| Remark 3.2 | `remark3_2` | proved |
| finite Preisach is a hysteresis operator; its loop area | `FinitePreisach.output_hysteresis`, `FinitePreisach.area` | proved |
| §III signs: `μ ≥ 0` ⇒ no clockwise loop, `μ ≤ 0` ⇒ no counterclockwise loop | `not_clockwise_of_nonneg`, `not_counterclockwise_of_nonpos` | proved, finite form |
| eq. (4) is a hysteresis operator; its loop area by Fubini | `IntegralPreisach.output_hysteresis`, `IntegralPreisach.area` | proved |
| Thm. 3.3 (CDC Prop. 3.1) | `IntegralPreisach.theorem3_3_moments`, from `theorem3_3` and `theorem3_3_of_signs` | proved, with the two-dimensional hypotheses of the TAC proof (see finding 3) |
| Thm. 3.3 is satisfiable | `butterflyWitness_isButterfly` | every hypothesis of `theorem3_3_moments` proved for one weight |
| Cor. 3.4 (CDC Prop. 3.2) | `IntegralPreisach.corollary3_4`, `FinitePreisach.corollary3_4` | proved, with the reflection about `B` and `u_min + u_max = κ` |
| Cor. 3.4 is satisfiable | `antisymWitness_isButterfly` | an integral operator that is a butterfly operator |
| Lemma 4.4 | `FinitePreisach.lemma4_4`, `IntegralPreisach.lemma4_4` | proved on any hysteresis loop |
| Thm. 4.7 | `FinitePreisach.theorem4_7`, `IntegralPreisach.theorem4_7` | proved; integral hypotheses demonstrated by `antisymWitness_isMultiloop` |
| every relay over one period | `relay_rising`, `relay_falling`, `relay_periodic` | proved for switching, down-only, up-only and frozen relays |
| definitions are satisfiable | `twoRelay_isButterfly`, `twoRelay_isMultiloop` | a 2-relay operator that is both |
| Cor. 5.1 (Lur'e) | — | not formalized (needs LaSalle's invariance principle) |

## Findings about the paper's text

Findings 1 and 2 are proved in Lean in `ButterflyCharacterization/Domain/Model/Butterfly.lean`.
Finding 3 records what the TAC proof uses where the printed condition is undefined.

1. **Antisymmetry in Cor. 3.4.** Both papers write "μ(α, β) = −μ(−α, −β)". For `α > β` the point
   `(−α, −β)` has `−α < −β` and so lies outside the Preisach plane, and the map ignores `κ`.
   The reflection about `B = {α = −β + κ}` that maps the plane to itself is
   `(α, β) ↦ (κ − β, κ − α)`; the Lean statements use it.
2. **Input rule in Cor. 3.4.** The TAC paper asks for `u_max = −u_min + 2κ`.
   `corollary3_4_paper_input_counterexample` gives an operator antisymmetric about `α + β = 1`
   and the input `u_min = −1/2`, `u_max = 5/2`, which satisfies the printed rule, and the loop
   area is `−4`. With `u_min + u_max = κ` the area is `0` (`corollary3_4_symmetric_input`).
3. **Moment conditions in Thm. 3.3.** Both papers state (5) and (6) "for all `(α, β) ∈ P`"
   without defining the bound `r`. The TAC proof instead uses divergence of the area added by
   extending the input range. `theorem3_3_moments` formalizes that: non-integrability of
   `μ (α − β)` on `P₁₊^ext = {β > β₁, α ≥ α₁}` and `P₁₋^ext = {β ≤ β₁, α < α₁}`, with the sign
   of `μ` fixed on each. It does not claim to define the printed `r`.

## Prerequisites

* Lean 4, toolchain `leanprover/lean4:v4.35.0` (`lean-toolchain`).
* Mathlib `v4.35.0` (`lakefile.lean`, pinned to a commit in `lake-manifest.json`).
* `lake`, which ships with the Lean toolchain.
* Disk for the Mathlib build cache; the measured `.lake` directory of this checkout is 7.8 GB.

## Build and check the proofs

```bash
lake exe cache get      # prebuilt Mathlib, once
lake build              # every theorem
```

`lake build` replays the existing build when `.lake/build` is present and rebuilds only changed
modules. A successful run ends with `Build completed successfully`; the only warning is that
`ButterflyCharacterization/Domain/Abstractions/Operator.lean` imports `Mathlib` without the
module system.

## Test

```bash
lake build Tests                      # unit tier
lake build butterfly_cli run_tests    # the two executables
lake exe run_tests                    # component, live and e2e tiers
```

| Tier | Command | What it checks |
|---|---|---|
| unit | `lake build Tests` | axiom audit of every declaration; 19 pinned statements; non-vacuity examples; 5 pinned service outputs |
| component | `lake exe run_tests` | the outbound adapters through their ports |
| live | `lake exe run_tests` | the built `butterfly_cli` as a subprocess: output and exit codes |
| e2e | `lake exe run_tests` | `runAnalysis` through all three ports; the `Float` area equals the proved area in four cases, and the simulated area converges to it as samples grow |

Measured on 2026-12-16 at commit `f84c324`: `lake build` exit 0 (9072 jobs); `lake build Tests`
exit 0 with `axiom audit: 515 declarations in 25 modules, all standard`; `lake exe run_tests`
exit 0 with 4/4 component, 8/8 live and 10/10 e2e checks passing.

## Use the command-line analysis

`butterfly_cli list` prints the built-in ensembles.
`butterfly_cli <ensemble> <u_min> <u_max> [samples]` simulates two periods of
`(m + M)/2 − (M − m)/2 · cos t`, with 1000 samples per period by default and at least 4, and
prints the area from the proved formula and the simulated shoelace area of the second period.
Exit code `0` is success; `1` is a bad argument or an unknown ensemble.

```text
$ lake exe butterfly_cli two-relay -1 1
ensemble         : two-relay
input            : u_min = -1.000000, u_max = 1.000000, 1000 samples/period
switching relays : 2
area, formula    : 0.000000   (2 Σ_switching w (α − β), FinitePreisach.area)
area, simulated  : 0.002728   (shoelace over the 2nd period)
crossover levels : 900 sampled interior levels with Σ_Ω w = 0
```

The built-in ensembles are `two-relay` (`twoRelay`), `reflected-pair` (`reflectedPair`) and
`positive` (the first relay of `twoRelay`); see
`ButterflyCharacterization/Adapters/Outbound/BuiltinEnsembles.lean`.

## Layout

```text
.
├── ButterflyCharacterization.lean      # root module: imports every module
├── ButterflyCharacterization/
│   ├── Domain/
│   │   ├── Abstractions/               # Operator.lean, Loop.lean, Ports.lean
│   │   ├── Model/                      # the theorems over ℝ, one result per module
│   │   └── Services/                   # LoopAnalysisService.lean, the Float analysis
│   ├── Adapters/Inbound/CliController.lean
│   ├── Adapters/Outbound/              # BuiltinEnsembles.lean, ConsoleTelemetry.lean
│   └── Main.lean                       # composition root of butterfly_cli
├── tests/                              # unit, component, live, e2e, support
├── lakefile.lean                       # targets: ButterflyCharacterization, Tests, run_tests, butterfly_cli
├── docs/architecture.md                # product tree, module responsibilities, failure modes
└── docs/decisions.md                   # binding decisions with dates and commit SHAs
```

`docs/architecture.md` assigns one responsibility to each module and lists the external
dependencies and the failure modes.

## Scope and known gaps

* Thm. 3.3 uses the two-dimensional conditions of the TAC proof rather than an interpretation
  of the undefined `r` in (5)–(6).
* Inputs are `C¹`; the paper assumes absolutely continuous.
* The `Float` analysis is not proved correct. The e2e tier compares it with the proved values.
* Cor. 5.1 (Lur'e) is not formalized.

## Licence

The repository contains no licence file, so no licence is granted: copyright remains with the
author and reuse requires permission. The sources are published at
<https://github.com/mavasbel-research/lean-butterfly-multiloop-characterization>.
