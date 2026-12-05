import Mathlib

/-!
An explicit optimal Sobolev extension bound on an interval at p=2.
Source: https://mathoverflow.net/questions/344831
Credit: @RGerhardt-Pressmind

For Ω=(0,L), the energy-minimizing extension equals u(0) exp(x) on the left and u(L) exp(L−x) on the right. Its outside H¹ energy is exactly the sum of the two squared traces. Thus the least constant below is the square of the minimal H¹ extension-operator norm. This is a sharp quantitative case of the source’s question about geometric dependence.
-/
namespace OMA.S_mo_344831

open MeasureTheory
noncomputable def bulk (L:ℝ) (u:ℝ→ℝ) := ∫ x in (0:ℝ)..L, (deriv u x)^2+(u x)^2
def ends (L:ℝ) (u:ℝ→ℝ) := (u 0)^2+(u L)^2
noncomputable def normSq (L:ℝ) : Set ℝ := {K | ∀ u:ℝ→ℝ, ContDiff ℝ 1 u →
  bulk L u + ends L u ≤ K*bulk L u}
noncomputable def alpha (L:ℝ) := Real.tanh (L/2)
noncomputable def extremal (L x:ℝ) := Real.cosh (x-L/2)
noncomputable def defect (L:ℝ) (u:ℝ→ℝ) :=
  ∫ x in (0:ℝ)..L, (deriv u x - Real.tanh (x-L/2)*u x)^2

theorem main : ∀ L:ℝ, 0<L → IsLeast (normSq L) (1+(alpha L)⁻¹) := by
  sorry

end OMA.S_mo_344831
