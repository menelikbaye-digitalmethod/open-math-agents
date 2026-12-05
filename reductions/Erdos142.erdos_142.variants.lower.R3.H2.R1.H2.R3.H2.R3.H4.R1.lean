import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R3_H2_R3
import Mathlib

/-!
# # Uniform explicit constants for the 5-AP and 6-AP spectral steps and the interval `k ≥ 7` step

The target is step `H4` of reduction `R3.H2.R1.H2.R3.H2.R3` of Erdős 142: the conjunction of a
fifth-order spectral step, a sixth-order spectral step, and the super-polylogarithmic progression
statement in intervals of the integers for every `k ≥ 7`.

Each half is proved in the literature with explicit numerical constants and an explicit threshold.
This reduction isolates that quantitative content:

* `H1` is the five-term spectral step at the explicit constants `A = 2`, `c = 1/4`, `3 ≤ q`;
* `H2` is the six-term spectral step at the explicit constants `A = 2`, `c = 1/4`, `3 ≤ q`;
* `H3` is the interval progression statement at the same explicit constants `A = 2`, `c = 1/4` and
  the explicit threshold `3 ≤ N`.

`main` only reintroduces the existential constants and replaces the explicit thresholds by the
eventual filter, so the difficulty of the step is entirely in `H1`, `H2` and `H3`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R3_H2_R3_H4_R1

open Real Filter
open scoped BigOperators

/-- The five-term spectral step at the explicit constants `A = 2`, `c = 1/4`. -/
def H1 : Prop :=
  ∀ q : ℕ, 3 ≤ q → ∀ [Fact q.Prime], ∀ E : Finset (ZMod q),
    let α : ℝ := (E.card : ℝ) / (q : ℝ)
    let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    (q : ℝ) * exp (-(1 / 4 : ℝ) * log (log (q : ℝ)) ^ (2 : ℝ)) < (E.card : ℝ) →
    (∃ ξ : ZMod q → ZMod q → ZMod q,
      (q : ℝ) ^ 4 * (α ^ 5 / 10) ^ 16 ≤
        ∑ h₁ : ZMod q, ∑ h₂ : ZMod q,
          ‖∑ x : ZMod q, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
            Complex.exp (2 * π * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2) →
    ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 5 → a + (i : ZMod q) * d ∈ E

/-- The six-term spectral step at the explicit constants `A = 2`, `c = 1/4`. -/
def H2 : Prop :=
  ∀ q : ℕ, 3 ≤ q → ∀ [Fact q.Prime], ∀ E : Finset (ZMod q),
    let α : ℝ := (E.card : ℝ) / (q : ℝ)
    let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    let g1 : ZMod q → ZMod q → ℝ := fun h₁ x => f x * f (x + h₁)
    let g2 : ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ x => g1 h₁ x * g1 h₁ (x + h₂)
    let g3 : ZMod q → ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ h₃ x => g2 h₁ h₂ x * g2 h₁ h₂ (x + h₃)
    let g4 : ZMod q → ZMod q → ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ h₃ h₄ x => g3 h₁ h₂ h₃ x * g3 h₁ h₂ h₃ (x + h₄)
    (q : ℝ) * exp (-(1 / 4 : ℝ) * log (log (q : ℝ)) ^ (2 : ℝ)) < (E.card : ℝ) →
    (q : ℝ) ^ 6 * (α ^ 6 / 12) ^ 32 ≤
      ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ h₅ : ZMod q, ∑ x : ZMod q,
        g4 h₁ h₂ h₃ h₄ x * g4 h₁ h₂ h₃ h₄ (x + h₅) →
    ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 6 → a + (i : ZMod q) * d ∈ E

/-- The super-polylogarithmic `k`-term progression statement in `{1, …, N}` at the explicit
constants `A = 2`, `c = 1/4`. -/
def H3 : Prop :=
  ∀ k : ℕ, 7 ≤ k → ∀ N : ℕ, 3 ≤ N → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
    (N : ℝ) * exp (-(1 / 4 : ℝ) * log (log (N : ℝ)) ^ (2 : ℝ)) < (S.card : ℝ) →
    ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R3_H2_R3.H4 := by
  rintro h5 h6 hint
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨2, 1 / 4, by norm_num, by norm_num, ?_⟩
    filter_upwards [eventually_ge_atTop 3] with q hq
    intro _inst E
    exact h5 q hq E
  · refine ⟨2, 1 / 4, by norm_num, by norm_num, ?_⟩
    filter_upwards [eventually_ge_atTop 3] with q hq
    intro _inst E
    exact h6 q hq E
  · intro k hk
    refine ⟨2, 1 / 4, by norm_num, by norm_num, ?_⟩
    filter_upwards [eventually_ge_atTop 3] with N hN
    intro S hS hdens
    exact hint k hk N hN S hS hdens

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R3_H2_R3_H4_R1
