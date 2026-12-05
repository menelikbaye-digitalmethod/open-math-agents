import Mathlib

/-!
# MathOverflow 303340: Is the set of norming vectors of a bounded linear operator weakly closed?

Source: https://mathoverflow.net/questions/303340
Credit: @YevhenDiachenko0

The question: let H be a separable Hilbert space, p ≥ 2, and T : H → L^p(ℝ^d) a bounded linear
operator; let M = {f ∈ H : ‖T f‖_{L^p} = ‖T‖ ‖f‖_H} be the set of norming vectors. Is M closed in
the weak topology of H? `main` states that M is weakly closed for every such H, p, d, T.

Conventions: H is a real Hilbert space (a type in `Type`), L^p(ℝ^d) is the real space
`MeasureTheory.Lp ℝ p volume` over `EuclideanSpace ℝ (Fin d)` with d ≥ 1, and the weak topology is
that of `WeakSpace ℝ H` (M is transported by `toWeakSpace`). The exponent p ranges over
`ℝ≥0∞` with 2 ≤ p, so p = ∞ is included, as in the question's own motivating example
`T : H¹(ℝ) → L^∞(ℝ)`; the instance `Fact (1 ≤ p)` is only needed for `Lp` to be a normed space.
-/

namespace OMA.S_mo_303340

open scoped ENNReal

theorem main : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)], 0 < d → 2 ≤ p →
    ∀ T : H →L[ℝ] MeasureTheory.Lp ℝ p
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))),
      IsClosed (toWeakSpace ℝ H '' {f : H | ‖T f‖ = ‖T‖ * ‖f‖}) := by
  sorry

end OMA.S_mo_303340
