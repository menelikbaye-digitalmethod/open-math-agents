import Mathlib

/-!
# A rank lower bound for matrices without directed two- or three-cycles

Source: https://mathoverflow.net/questions/266531, the real-matrix
formulation after the first divider.

The diagonal is nonzero. Vanishing of each cyclic triple product except
on the diagonal rules out directed two-cycles as well, by repeating one
index. The lower bound on rank is cubed to write it over the naturals.
-/

namespace OMA.S_mo_266531

theorem main :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
      (∀ i, A i i ≠ 0) →
      (∀ i j k, A i j * A j k * A k i ≠ 0 → i = j ∧ j = k) →
      n ^ 2 ≤ A.rank ^ 3 := by
  sorry

end OMA.S_mo_266531
