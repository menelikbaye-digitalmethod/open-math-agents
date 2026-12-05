import Mathlib

/-!
# The proposed partial-inner-product SVD factor need not minimize the loss

Source: usero, MathOverflow 91183 (2012-03-14),
https://mathoverflow.net/questions/91183 . We answer the specific proposal
`Z = U Σ^(1/2)` negatively, not the broader request for a different closed form.
One landmark (the first point), three distinct points in the plane, and one
output coordinate suffice. The data matrix is a single column `m`. A positive
singular value `s`, unit left column `u` and unit right scalar `v` give its
compact SVD exactly when `m i = u i * s * v` at every row. The squared
Frobenius loss is the sum of squared entry errors.
-/
namespace OMA.S_mo_91183

def column (x : Fin 3 → ℝ × ℝ) (i : Fin 3) : ℝ :=
  (x i).1 * (x 0).1 + (x i).2 * (x 0).2

noncomputable def loss (m z : Fin 3 → ℝ) : ℝ := ∑ i, (m i - z i * z 0)^2

/-- Even an exact fit can have strictly smaller loss than the proposed SVD factor. -/
theorem main : ∃ (x : Fin 3 → ℝ × ℝ) (u z : Fin 3 → ℝ) (s v : ℝ),
    Function.Injective x ∧ 0 < s ∧ (∑ i, (u i)^2) = 1 ∧ v^2 = 1 ∧
    (∀ i, column x i = u i * s * v) ∧ loss (column x) z = 0 ∧
    loss (column x) z < loss (column x) (fun i => u i * Real.sqrt s) := by
  sorry

end OMA.S_mo_91183
