import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.FunProp

namespace OMA.S_arxiv_2511_02111

open unitInterval

def fold (x y : I) : I := ⟨1 - (1 - (x : ℝ)) * (1 - (y : ℝ)), by
  constructor
  · have h := mul_le_mul (sub_le_self 1 x.2.1) (sub_le_self 1 y.2.1)
      (sub_nonneg.mpr y.2.2) (zero_le_one : (0 : ℝ) ≤ 1)
    linarith
  · exact sub_le_self 1 (mul_nonneg (sub_nonneg.mpr x.2.2) (sub_nonneg.mpr y.2.2))⟩

/-- Sridhar-Shapiro, Lemma 2.7.12. The selected coordinate is split off
from the other cube coordinates. The six displayed faces are the two
degeneracies and the four folded side faces in the twisting diagram. -/
theorem main : ∀ (n : ℕ) {X : Type*} [TopologicalSpace X]
    (h : C((Fin n → I) × I, X)),
    ∃ twist : C((Fin n → I) × I × I × I, X),
      (∀ u x y, twist (u, x, y, 0) = h (u, x)) ∧
      (∀ u x y, twist (u, x, y, 1) = h (u, y)) ∧
      (∀ u y t, twist (u, 0, y, t) = h (u, y * t)) ∧
      (∀ u y t, twist (u, 1, y, t) = h (u, fold y (σ t))) ∧
      (∀ u x t, twist (u, x, 0, t) = h (u, x * σ t)) ∧
      (∀ u x t, twist (u, x, 1, t) = h (u, fold x t)) := by
  sorry

end OMA.S_arxiv_2511_02111
