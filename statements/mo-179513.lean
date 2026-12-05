import Mathlib

/-!
# Equivalence of moments for Rademacher sums (Khintchine inequality)

Source: https://mathoverflow.net/questions/179513

The question: let `(x_i)_{i ∈ ℕ}` be independent centred `±1` Bernoulli (Rademacher) random
variables and let `p, q > 1`. There is a constant `C` such that every finite linear combination
`Y` of the `x_i` satisfies `C⁻¹ ‖Y‖_q ≤ ‖Y‖_p ≤ C ‖Y‖_q`. The question asks for a direct proof
of this fact (the Khintchine inequality); here we state and prove the fact itself.

Conventions.
* The random variables live on an arbitrary probability space `Ω` (with measure `ℙ`). Each `x i`
  is measurable with distribution `½ δ₁ + ½ δ₋₁`, and the family is mutually independent.
* A finite linear combination is `Y = ∑_{i ∈ s} a i * x i` for a finite set `s ⊆ ℕ` and real
  coefficients `a`.
* `‖Y‖_p` is the `L^p` norm `eLpNorm Y p ℙ = (𝔼 |Y|^p)^{1/p}`, taken in `ℝ≥0∞`.
* The constant `C > 0` depends only on `p` and `q`: it is chosen before the probability space,
  the family, the finite set and the coefficients, so it is uniform in the number of terms.
-/

namespace OMA.S_mo_179513

open MeasureTheory ProbabilityTheory

/-- `x` is a family of independent Rademacher random variables on `Ω`. -/
def IsRademacherFamily {Ω : Type} [MeasureSpace Ω] (x : ℕ → Ω → ℝ) : Prop :=
  (∀ i, Measurable (x i)) ∧ iIndepFun x (ℙ : Measure Ω) ∧
    ∀ i, (ℙ : Measure Ω).map (x i) =
      (2⁻¹ : ENNReal) • (Measure.dirac (1 : ℝ) + Measure.dirac (-1 : ℝ))

theorem main : ∀ p q : ℝ, 1 < p → 1 < q → ∃ C : ℝ, 0 < C ∧
    ∀ (Ω : Type) [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)] (x : ℕ → Ω → ℝ),
      IsRademacherFamily x → ∀ (s : Finset ℕ) (a : ℕ → ℝ),
        ENNReal.ofReal C⁻¹ * eLpNorm (fun ω => ∑ i ∈ s, a i * x i ω) (ENNReal.ofReal q) ℙ ≤
            eLpNorm (fun ω => ∑ i ∈ s, a i * x i ω) (ENNReal.ofReal p) ℙ ∧
          eLpNorm (fun ω => ∑ i ∈ s, a i * x i ω) (ENNReal.ofReal p) ℙ ≤
            ENNReal.ofReal C * eLpNorm (fun ω => ∑ i ∈ s, a i * x i ω) (ENNReal.ofReal q) ℙ := by
  sorry

end OMA.S_mo_179513
