import Mathlib

/-!
# An explicit determinant for the Jacobian with arbitrary weights

Source: https://mathoverflow.net/questions/73966
Credit: @marcusbuffett

The sum is indexed by permutations. Fixed points contribute weighted sums
over their other neighbors; moved indices contribute the product of their
edge weights and a squared product of coordinates. All diagonal weights
cancel, and no division by the coordinates is needed.
-/

namespace OMA.S_mo_73966

open Matrix

theorem main : ∀ (n : ℕ) (w : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) (s : ℝ),
    (∀ i j, 0 ≤ w i j) →
    let J : Matrix (Fin n) (Fin n) ℝ := fun i j =>
      (if i = j then s^2 + ∑ k, w i k * y k^2 else 0) - w i j * y i * y j
    J.det = ∑ p : Equiv.Perm (Fin n), p.sign •
      ((∏ i, if p i = i then s^2 + ∑ k ∈ Finset.univ.erase i, w i k * y k^2
             else -(w (p i) i)) * (∏ i, if p i = i then 1 else y i)^2) := by sorry

end OMA.S_mo_73966
