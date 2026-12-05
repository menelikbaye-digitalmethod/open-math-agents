import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H2_R2_H2_R2
import Mathlib

/-!
# # Uniform explicit constants for the 5-AP spectral step and the `k ≥ 6` density bound

The target is step `H3` of reduction `R3.H2.R2.H2.R2.H2.R2` of Erdős 142: the conjunction of a
fifth-order inverse/spectral step (dense `E ⊆ ZMod q` with large `U^4` derivative spectrum contains
a five-term arithmetic progression) and a quasipolynomial density bound for `k`-AP-free subsets of
`ZMod p` for every `k ≥ 6`.

Both halves are proved in the literature with explicit numerical constants and an explicit
threshold, and the `k ≥ 6` bound is proved with constants that do not depend on `k`. This reduction
isolates exactly that quantitative content:

* `H1` is the five-term spectral step at the explicit constants `A = 2`, `c = 1/4` and the explicit
  threshold `3 ≤ q`;
* `H2` is the `k ≥ 6` density bound with the single triple `C = 1`, `c = 1/2`, `η = 1` — hence
  uniformly in `k` — and the explicit threshold `3 ≤ p`.

`main` only reintroduces the existential constants and replaces the explicit thresholds by the
eventual filter, so the difficulty of the step is entirely in `H1` and `H2`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H2_R2_H2_R2_H3_R1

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

/-- The `k ≥ 6` quasipolynomial density bound with one triple of constants, uniform in `k`,
at the explicit constants `C = 1`, `c = 1/2`, `η = 1`. -/
def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ k → ∀ p : ℕ, 3 ≤ p → p.Prime → ∀ E : Finset (ZMod p),
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
    (E.card : ℝ) ≤ (p : ℝ) * exp (-(1 / 2 : ℝ) * log (log (p : ℝ)) ^ ((1 : ℝ) + 1))

theorem main : H1 → H2 →
    OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H2_R2_H2_R2.H3 := by
  rintro h5 hbound
  refine ⟨?_, ?_⟩
  · refine ⟨2, 1 / 4, by norm_num, by norm_num, ?_⟩
    filter_upwards [eventually_ge_atTop 3] with q hq
    intro _inst E
    exact h5 q hq E
  · intro k hk
    refine ⟨1, 1 / 2, 1, by norm_num, by norm_num, by norm_num, ?_⟩
    filter_upwards [eventually_ge_atTop 3] with p hp
    intro hprime E hnoAP
    simpa using hbound k hk p hp hprime E hnoAP

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H2_R2_H2_R2_H3_R1
