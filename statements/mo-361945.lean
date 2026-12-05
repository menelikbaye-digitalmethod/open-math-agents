import Mathlib

/-!
The admissible positive bases of the factorial tangent series.
Source: https://mathoverflow.net/questions/361945
Credit: @RGerhardt-Pressmind

Fractional real powers specify positive bases. The statement describes the shape of the convergence set. Its arithmetic content rules out the entire interval (0,1]. Above 1 the set is upward closed, with the explicit sufficient gap condition below. The actual upper threshold and the separate density question are not asserted.
-/
namespace OMA.S_mo_361945

open Filter
open scoped Topology
noncomputable def exponent (n : ℕ) : ℝ := Real.tan (n.factorial:ℝ) - (n.factorial:ℝ)
def conv (x : ℝ) := Summable (fun n : ℕ => x ^ exponent n)

theorem main : (∀ x : ℝ, 0<x → x≤1 → ¬conv x) ∧
  (∀ x y : ℝ, 1<x → x≤y → conv x → conv y) ∧
  ((∀ᶠ n : ℕ in atTop, exponent n ≤ -(n:ℝ)) → ∀ x : ℝ, 1<x → conv x) := by
  sorry

end OMA.S_mo_361945
