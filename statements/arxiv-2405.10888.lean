import Mathlib

namespace OMA.S_arxiv_2405_10888

open Filter MeasureTheory
open scoped Topology

/-- For irrational arguments, the irrationality exponent is at least
two by Dirichlet's theorem. This condition says it is at most two. -/
private def hasIrrationalityExponentTwo (α : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
    1 / (q : ℝ) ^ (2 + ε) ≤ |α - (p : ℝ) / q|

private noncomputable def moment (α : ℝ) (k : ℕ) (T : ℝ) : ℝ :=
  ∫ t in T..(2 * T),
    ‖HurwitzZeta.hurwitzZeta (α : UnitAddCircle) (1 / 2 + (t : ℂ) * Complex.I)‖ ^ (2 * k)

/-- Heap and Sahay, arXiv:2405.10888, Conjecture 1.
The normalized even moments converge to the factorial constant for
the two specified classes of irrational shift parameters. -/
theorem main :
    ∀ k : ℕ, ∀ α : ℝ, 0 < α → α ≤ 1 → Irrational α →
      ((IsAlgebraic ℚ α ∧ k ≤ (minpoly ℚ α).natDegree) ∨
        (¬ IsAlgebraic ℚ α ∧ hasIrrationalityExponentTwo α)) →
      Tendsto (fun T : ℝ => moment α k T / (T * (Real.log T) ^ k))
        atTop (𝓝 (k.factorial : ℝ)) := by
  sorry

end OMA.S_arxiv_2405_10888
