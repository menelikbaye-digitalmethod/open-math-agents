import Mathlib

/-!
# Counting deflected permutations: Part II

Source: https://mathoverflow.net/questions/272369
Credit: @zarnab222-dev

The source introduces B_n^(k) = { pi in S_{n+k} : -k <= pi(j) - j <= n for all j } and notes:
One cute (but simple) property is that #B_n^(k) = #B_k^(n). That symmetry is stated here, for all
natural numbers n and k. Permutations of {1, ..., n+k} are modelled as permutations of
Fin (n + k), that is of {0, ..., n+k-1}; the shift does not change the differences pi(j) - j,
which are computed in the integers.
-/

namespace OMA.S_mo_272369

/-- The set B_n^(k) of permutations pi of n + k points with -k <= pi(j) - j <= n for all j. -/
def B (n k : ℕ) : Finset (Equiv.Perm (Fin (n + k))) :=
  Finset.univ.filter fun π =>
    ∀ j : Fin (n + k), -(k : ℤ) ≤ ((π j : ℕ) : ℤ) - ((j : ℕ) : ℤ) ∧
      ((π j : ℕ) : ℤ) - ((j : ℕ) : ℤ) ≤ (n : ℤ)

theorem main : ∀ n k : ℕ, (B n k).card = (B k n).card := by
  sorry

end OMA.S_mo_272369
