import Mathlib

/-!
For a binary matrix the scalar product of two different columns counts their
common ones. The hypothesis that this count is at most one is precisely the
exclusion of a 2 × 2 biclique. The displayed inequality bounds the square of
the Euclidean operator norm by 2n − 1, giving a bound of order √n.
Source: https://mathoverflow.net/questions/407449
-/

namespace OMA.S_mo_407449

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
    (∀ i j, A i j = 0 ∨ A i j = 1) →
    (∃ r c : Equiv.Perm (Fin n), ∀ i j, i < j → A (r i) (c j) = 0) →
    (∀ j k, j ≠ k → ∑ i, A i j * A i k ≤ 1) →
    ∀ x : Fin n → ℝ, ∑ i, (∑ j, A i j * x j)^2 ≤
      (2 * (n : ℝ) - 1) * ∑ j, (x j)^2 := by sorry

end OMA.S_mo_407449
