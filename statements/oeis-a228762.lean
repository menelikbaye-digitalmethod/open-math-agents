import Mathlib

/-!
# A228762: Number of undirected circular permutations i_1,...,i_{n-1} of 1,...,n-1 with i_1-i_2, ..., i_{n-2}-i_{n-1}, i_{n-1}-i_1 pairwise distinct modulo n.

Source: https://oeis.org/A228762
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A228762 (Zhi-Wei Sun, Sep 03 2013): Conjecture: a(n) >
0 for any odd number n > 1.

Conventions:
* The sequence has offset 3 (data 1, 0, 1, 0, 7, 0, 39, 0, 419, 0, 7208, 0, ...).
* A circular permutation i_1, ..., i_{n-1} of 1, ..., n-1 is rendered as an injective map g from
  `Fin (n - 1)` to `ZMod n` avoiding 0 (by counting, its image is exactly the residues of 1, ...,
  n-1, so g is a bijection onto them); the cyclic successor of position k is `finRotate (n - 1) k`
  (the last position is followed by the first), so the differences are g k - g (finRotate (n - 1)
  k), and `pairwise distinct modulo n` says that this map is injective.
* a(n) > 0 says that such a permutation exists (undirected counting does not affect existence).
-/

namespace OMA.S_oeis_a228762

/-- The conjecture recorded in A228762. -/
theorem main : ∀ n : ℕ, Odd n → 1 < n → ∃ g : Fin (n - 1) → ZMod n, Function.Injective g ∧
    (∀ k, g k ≠ 0) ∧ Function.Injective (fun k => g k - g (finRotate (n - 1) k)) := by
  sorry

end OMA.S_oeis_a228762
