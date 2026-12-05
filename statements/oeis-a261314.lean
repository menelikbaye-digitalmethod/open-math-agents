import Mathlib

/-!
# OEIS A261314: Rocket Sequence 34

Source: https://oeis.org/A261314
Credit: Sudharsan Rajendiran

A261314 is the orbit of 34 under the map A073846: a(0) = 34 and a(n) = A073846(a(n-1)), where
A073846(2m) is the m-th prime and A073846(2m-1) is the m-th nonprime (A018252: 1, 4, 6, 8, 9, ...).
The author of the entry conjectures that the orbit is not periodic, i.e. that it takes infinitely
many distinct values (it was checked up to a(86) = 1091595086717 without returning to 34).

Conventions: `Nat.nth p k` is 0-indexed, so the m-th prime is `Nat.nth Nat.Prime (m - 1)` and the
m-th positive nonprime is `Nat.nth (fun k => 0 < k ∧ ¬ k.Prime) (m - 1)`. The map is only applied
to positive arguments (all terms are positive). We state the conjecture as: the set of values of
the sequence is infinite.
-/

namespace OMA.S_oeis_a261314

/-- A073846(n) for n ≥ 1: the (n/2)-th prime for even n, the ((n+1)/2)-th positive nonprime for odd n. -/
noncomputable def f (n : ℕ) : ℕ :=
  if n % 2 = 0 then Nat.nth Nat.Prime (n / 2 - 1)
  else Nat.nth (fun k => 0 < k ∧ ¬ k.Prime) ((n + 1) / 2 - 1)

/-- A261314(n): the n-th iterate of A073846 starting from 34. -/
noncomputable def a (n : ℕ) : ℕ := f^[n] 34

theorem main : (Set.range a).Infinite := by
  sorry

end OMA.S_oeis_a261314
