import Mathlib

/-!
# OEIS A121716: Fixed points of the permutation A121711

Source: https://oeis.org/A121716
Credit: Sudharsan Rajendiran

A121711 is the lexicographically earliest permutation of the positive integers such that
gcd(s(k-1) + 1, a(k)) > gcd(s(k-1), a(k) + 1), where s(k-1) is the sum of the preceding terms;
a(1) = 1. A121716 lists its fixed points: 1, 2, 14, 16, 25, 28, 85, 163, 237.
The entry conjectures that the sequence is finite. We state: the set of fixed points of A121711
is finite.

Conventions: A121711 is built greedily (each term is the least positive integer not yet used that
satisfies the gcd condition), which reproduces the OEIS data. The list terms n holds
a(1), ..., a(n + 1); A121711 has offset 1.
-/

namespace OMA.S_oeis_a121716

/-- The next term after the list l of earlier terms: the least unused positive m with
gcd(sum l + 1, m) > gcd(sum l, m + 1). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ Nat.gcd (l.sum + 1) m > Nat.gcd l.sum (m + 1)}

/-- terms n = [a(1), ..., a(n + 1)] for A121711. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => terms n ++ [next (terms n)]

/-- A121711(n), offset 1. -/
noncomputable def A121711 (n : ℕ) : ℕ :=
  (terms (n - 1)).getLastD 0

theorem main : {n : ℕ | 1 ≤ n ∧ A121711 n = n}.Finite := by
  sorry

end OMA.S_oeis_a121716
