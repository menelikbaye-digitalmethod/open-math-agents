import Mathlib

/-!
# OEIS A145384: Fermat near misses bracketed by successive terms of A141326

Source: https://oeis.org/A145384
Credit: Sudharsan Rajendiran

A050791 lists, in increasing order, the numbers `z` such that `x^3 + y^3 = z^3 + 1` for some
integers `1 < x < y < z` (Fermat near misses). A141326 is its subsequence `b(n) = 9 n^4 + 3 n`
(`n ≥ 1`). A145384(n) (offset 1) is the number of terms of A050791 lying strictly between
`b(n-1)` and `b(n)`, where `b(0) = 0` (so `a(1)` counts the terms below `b(1) = 12`); this matches
the entry's formula `a(n) = A145383(n) - A145383(n-1) - 1` and its data.

The entry conjectures that the mean `(a(1) + ... + a(n))/n` tends to `0` as `n` tends to infinity.
We state this as a limit of real numbers.
-/

namespace OMA.S_oeis_a145384

/-- `z` is a term of A050791: `x^3 + y^3 = z^3 + 1` for some `1 < x < y < z`. -/
def IsNearMiss (z : ℕ) : Prop :=
  ∃ x y : ℕ, 1 < x ∧ x < y ∧ y < z ∧ x ^ 3 + y ^ 3 = z ^ 3 + 1

/-- A141326(n) = 9 n^4 + 3 n for `n ≥ 1`; here also `b 0 = 0`. -/
def b (n : ℕ) : ℕ := 9 * n ^ 4 + 3 * n

open Classical in
/-- A145384(n) for `n ≥ 1`: the number of terms of A050791 strictly between `b(n-1)` and `b(n)`. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Finset.Ioo (b (n - 1)) (b n)).filter IsNearMiss).card

theorem main :
    Filter.Tendsto (fun n : ℕ => (∑ m ∈ Finset.Icc 1 n, (a m : ℝ)) / (n : ℝ))
      Filter.atTop (nhds 0) := by
  sorry

end OMA.S_oeis_a145384
