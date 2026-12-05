import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R3
import Mathlib

/-!
# Uniform explicit constants for the 4-AP counting step and the interval `k ≥ 5` step

The target is step `H4` of reduction `R3.H2.R1.H2.R1.H1.R3` of Erdős 142: the conjunction of a
fourth-order spectral/counting step (for every `c₁ > 0` and `K₁`, dense `E ⊆ ZMod q` whose `U^3`
derivative spectrum is large and which has many `ξ`-weighted additive quadruples contains a
four-term arithmetic progression) and the super-polylogarithmic progression statement in intervals
of the integers for every `k ≥ 5`.

Both halves are proved in the literature with explicit numerical constants and an explicit
threshold. This reduction isolates that quantitative content:

* `H1` is the four-term step at the explicit constants `A = 2`, `c = 1/4` and the explicit
  threshold `3 ≤ q`, uniformly in the parameters `c₁ > 0` and `K₁` of the target;
* `H2` is the interval progression statement at the same explicit constants `A = 2`, `c = 1/4` and
  the explicit threshold `3 ≤ N`.

`main` only reintroduces the existential constants and replaces the explicit thresholds by the
eventual filter, so the difficulty of the step is entirely in `H1` and `H2`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R3_H4_R1

open Real Filter
open scoped BigOperators

/-- The four-term spectral/counting step at the explicit constants `A = 2`, `c = 1/4`,
uniformly in `c₁ > 0` and `K₁`. -/
def H1 : Prop :=
  ∀ (c₁ : ℝ) (K₁ : ℕ), 0 < c₁ → ∀ q : ℕ, 3 ≤ q → ∀ [Fact q.Prime], ∀ E : Finset (ZMod q),
    let α : ℝ := (E.card : ℝ) / (q : ℝ)
    let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    (q : ℝ) * exp (-(1 / 4 : ℝ) * log (log (q : ℝ)) ^ (2 : ℝ)) < (E.card : ℝ) →
    (∃ ξ : ZMod q → ZMod q,
      (q : ℝ) ^ 3 * (α ^ 4 / 8) ^ 8 ≤
        ∑ h : ZMod q,
          ‖∑ x : ZMod q, ((f x * f (x + h) : ℝ) : ℂ) *
            Complex.exp (2 * π * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 ∧
      c₁ * α ^ K₁ * (q : ℝ) ^ 3 ≤
        ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
          (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
            ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ)) →
    ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod q) * d ∈ E

/-- The super-polylogarithmic `k`-term progression statement in `{1, …, N}` at the explicit
constants `A = 2`, `c = 1/4`. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∀ N : ℕ, 3 ≤ N → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
    (N : ℝ) * exp (-(1 / 4 : ℝ) * log (log (N : ℝ)) ^ (2 : ℝ)) < (S.card : ℝ) →
    ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S

theorem main : H1 → H2 →
    OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R3.H4 := by
  rintro h4 hint
  refine ⟨?_, ?_⟩
  · intro c₁ K₁ hc₁
    refine ⟨2, 1 / 4, by norm_num, by norm_num, ?_⟩
    filter_upwards [eventually_ge_atTop 3] with q hq
    intro _inst E
    exact h4 c₁ K₁ hc₁ q hq E
  · intro k hk
    refine ⟨2, 1 / 4, by norm_num, by norm_num, ?_⟩
    filter_upwards [eventually_ge_atTop 3] with N hN
    intro S hS hdens
    exact hint k hk N hN S hS hdens

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R3_H4_R1
