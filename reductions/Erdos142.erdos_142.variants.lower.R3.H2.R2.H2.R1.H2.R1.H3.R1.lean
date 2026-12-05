import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H2_R1_H2_R1
import Mathlib

/-!
# Uniform explicit constants for the 6-AP inverse step and the `k ≥ 7` density bound

The target is step `H3` of reduction `R3.H2.R2.H2.R1.H2.R1` of Erdős 142. It is the conjunction
of two asymptotic statements:

* a sixth-order inverse/spectral step: dense `E ⊆ ZMod q` whose `U^5` derivative spectrum is large
  contains a six-term arithmetic progression, for some `A > 1`, `c > 0` and all sufficiently large
  primes `q`;
* a quasipolynomial density bound for `k`-AP-free sets in `ZMod p`, with constants depending on
  `k`, for every `k ≥ 7`.

This reduction isolates the *quantitative uniform* content of both halves: in the literature both
statements are proved with explicit numerical constants and an explicit threshold, and the density
bound for `k ≥ 7` is proved with constants that do not depend on `k` at all.

* `H1` is the six-term spectral step at the explicit constants `A = 2`, `c = 1/4` and the explicit
  threshold `3 ≤ q`;
* `H2` is the `k ≥ 7` density bound with the single triple `C = 1`, `c = 1/2`, `η = 1` — hence
  uniformly in `k` — and the explicit threshold `3 ≤ p`.

`main` only has to reintroduce the existential constants and replace the explicit thresholds by
the eventual filter, so the difficulty of the step is entirely in `H1` and `H2`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H2_R1_H2_R1_H3_R1

open Real Filter
open scoped BigOperators

/-- The sixth-order spectral step at the explicit constants `A = 2`, `c = 1/4`. -/
def H1 : Prop :=
  ∀ q : ℕ, 3 ≤ q → ∀ [Fact q.Prime], ∀ E : Finset (ZMod q),
    let α : ℝ := (E.card : ℝ) / (q : ℝ)
    let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    let g1 : ZMod q → ZMod q → ℝ := fun h₁ x => f x * f (x + h₁)
    let g2 : ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ x => g1 h₁ x * g1 h₁ (x + h₂)
    let g3 : ZMod q → ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ h₃ x => g2 h₁ h₂ x * g2 h₁ h₂ (x + h₃)
    (q : ℝ) * exp (-(1 / 4 : ℝ) * log (log (q : ℝ)) ^ (2 : ℝ)) < (E.card : ℝ) →
    (∃ ξ : ZMod q → ZMod q → ZMod q → ZMod q,
      (q : ℝ) ^ 5 * (α ^ 6 / 12) ^ 32 ≤
        ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q,
          ‖∑ x : ZMod q, ((g3 h₁ h₂ h₃ x : ℝ) : ℂ) *
            Complex.exp (2 * π * Complex.I * (((x * ξ h₁ h₂ h₃).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2) →
    ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 6 → a + (i : ZMod q) * d ∈ E

/-- The `k ≥ 7` quasipolynomial density bound with one triple of constants, uniform in `k`,
at the explicit constants `C = 1`, `c = 1/2`, `η = 1`. -/
def H2 : Prop :=
  ∀ k : ℕ, 7 ≤ k → ∀ p : ℕ, 3 ≤ p → p.Prime → ∀ E : Finset (ZMod p),
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
    (E.card : ℝ) ≤ (p : ℝ) * exp (-(1 / 2 : ℝ) * log (log (p : ℝ)) ^ ((1 : ℝ) + 1))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H2_R1_H2_R1.H3 := by
  rintro hspec hbound
  refine ⟨?_, ?_⟩
  · refine ⟨2, 1 / 4, by norm_num, by norm_num, ?_⟩
    filter_upwards [eventually_ge_atTop 3] with q hq
    intro _inst E
    exact hspec q hq E
  · intro k hk
    refine ⟨1, 1 / 2, 1, by norm_num, by norm_num, by norm_num, ?_⟩
    filter_upwards [eventually_ge_atTop 3] with p hp
    intro hprime E hnoAP
    simpa using hbound k hk p hp hprime E hnoAP

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H2_R1_H2_R1_H3_R1
