# Binding decisions

One row per decision that constrains the formalization or the tool. The date is the commit date
and the SHA is the commit that introduced the decision.

| Date | Commit | Decision |
|---|---|---|
| 2026-10-24 | `4f50792` | Formalize the butterfly and multiloop characterization of the TAC 2022 article in Lean 4 with Mathlib. |
| 2026-10-24 | `4f50792` | Split the code in layers: definitions and ports in `Domain/Abstractions`, results over `ℝ` in `Domain/Model`, the `Float` analysis in `Domain/Services`, the CLI in `Adapters`, the composition root in `Main.lean`. |
| 2026-10-24 | `4f50792` | Leave Cor. 5.1 (Lur'e) out of scope; it needs LaSalle's invariance principle. |
| 2026-10-26 | `99dea2d` | Pin the Lean toolchain to `leanprover/lean4:v4.35.0` and Mathlib to `v4.35.0`, and state no coverage or verification claim that was not measured. |
| 2026-10-27 | `d7f1333` | Replace the first abstract encoding (`ElementaryRelay`, `LoopArea`, `Crossover`, `ButterflyAnalysisService`, `SimulatedButterfly`) with a faithful transcription of the TAC definitions. |
| 2026-10-27 | `d7f1333` | Encode eq. (2) in closed form with the predicates `SwitchedUp` and `SwitchedDown`, so causality and rate independence are provable. |
| 2026-10-27 | `d7f1333` | Restrict inputs to `C¹` simple periodic inputs with one minimum and one maximum per period; the paper assumes absolutely continuous inputs. |
| 2026-10-27 | `d7f1333` | Require `t_p ≤ t₁` in `IsHysteresisLoop`, so the period `[t₁, t₁ + T]` used for the area lies in the periodic regime. |
| 2026-10-27 | `d7f1333` | Gate every build on the axiom audit: only `propext`, `Classical.choice` and `Quot.sound`, so `sorry`, added axioms and `native_decide` fail. |
| 2026-10-27 | `d7f1333` | Pin the statement of every formalized paper result with `#guard_msgs`, so a change to a hypothesis or conclusion fails the build. |
| 2026-10-27 | `d7f1333` | Keep the `Float` analysis unproved and compare it with the proved areas in the e2e tier instead of proving the floating-point code. |
| 2026-10-27 | `d7f1333` | Give `butterfly_cli` a fixed contract: 1000 samples per period by default, at least 4, `u_min < u_max`, exit code 1 for a bad argument or an unknown ensemble. |
| 2026-10-27 | `e174924` | Drop the `AllSwitch` hypothesis: state Lemma 4.4 and Thm. 4.7 for every relay configuration, using the closed band `βᵢ ≤ υ ≤ αᵢ` for the finite switching set `Ω_υ`. |
| 2026-10-27 | `8001591` | Represent the paper's interface `L₀` by a measurable initial relay state `r₀ ∈ [−1, 1]`; only relays that never switch keep it on a period with `T ≤ t₁`. |
| 2026-10-27 | `8001591` | Prove the loop area of the integral operator (4) by Fubini from Lemma 3.1, on any hysteresis loop. |
| 2026-10-28 | `96e4e7b` | State Thm. 3.3 with the two-dimensional conditions of the TAC proof — the sign of `μ` on `{β > β₁, α ≥ α₁}` and on `{β ≤ β₁, α < α₁}`, and non-integrability of `μ (α − β)` on both — not with the undefined printed bound `r`. |
| 2026-10-28 | `96e4e7b` | Give every main theorem a witness that meets all of its hypotheses, starting with `butterflyWitness_isButterfly`. |
| 2026-11-02 | `58943e9` | Attribute the statements to CDC 2018 Propositions 3.1 and 3.2 and the proofs to the TAC 2022 article. |
| 2026-11-02 | `0a337dd` | Lift Lemma 4.4 and Thm. 4.7 to the integral operator through the proved branch gap `y⁺(υ) − y⁻(υ) = −2 ∬_{Ω_υ} μ`. |
| 2026-11-25 | `f84c324` | Keep machine-specific absolute paths out of the documentation. |
