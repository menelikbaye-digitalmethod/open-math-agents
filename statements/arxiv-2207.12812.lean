import Mathlib

/-!
# Planes in Schatten spaces

Heinävaara, "Planes in Schatten-3", Conjecture 1.0.2,
https://arxiv.org/abs/2207.12812.

For compact Hilbert-space operators the singular values agree with the
operator-norm errors of best finite-rank approximation. The assertion
uses the p-th power of the norm identity on the real span of two operators
and the realization in real Lᵖ on (0, 1) described after Theorem 1.0.1.
-/

namespace OMA.S_arxiv_2207_12812

open MeasureTheory

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The singular value with zero-based index `n` of a compact operator. -/
noncomputable def singularValue (A : H →L[ℂ] H) (n : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ B : H →L[ℂ] H,
    FiniteDimensional ℂ B.toLinearMap.range ∧
    Module.finrank ℂ B.toLinearMap.range ≤ n ∧ r = ‖A - B‖}

/-- Membership in the Schatten-p class. -/
def InSchatten (p : ℝ) (A : H →L[ℂ] H) : Prop :=
  IsCompactOperator (A : H → H) ∧
    Summable (fun n : ℕ => Real.rpow (singularValue A n) p)

theorem main : ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (p : ℝ), 1 ≤ p → ∀ A B : H →L[ℂ] H, InSchatten p A → InSchatten p B →
    let μ : Measure ℝ := volume.restrict (Set.Ioo 0 1)
    ∃ f g : ℝ → ℝ,
      MemLp f (ENNReal.ofReal p) μ ∧ MemLp g (ENNReal.ofReal p) μ ∧
      ∀ a b : ℝ,
        (∑' n : ℕ, Real.rpow (singularValue ((a : ℂ) • A + (b : ℂ) • B) n) p) =
          ∫ x, Real.rpow |a * f x + b * g x| p ∂μ := by
  sorry

end OMA.S_arxiv_2207_12812
