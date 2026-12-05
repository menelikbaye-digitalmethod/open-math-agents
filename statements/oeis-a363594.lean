import Mathlib

/-!
# OEIS A363594: halves of even terms of A359804 after two odd terms

Source: https://oeis.org/A363594
Credit: Sudharsan Rajendiran

Let `b = A359804`: `b(1) = 1`, `b(2) = 2`, and for `n ≥ 3`, if `p` is the smallest prime not
dividing `b(n-2) b(n-1)`, then `b(n)` is the smallest multiple of `p` not yet in the sequence.
A363594 lists the values `b(k)/2` for those `k` with `b(k-1)` and `b(k-2)` both odd (then `p = 2`
and `b(k)` is even). David James Sycamore (Jun 2023) conjectures that the set
`(A000079 minus {1}) ∪ (A000040 minus {3, 5, 7, 11})` (powers of 2 greater than 1, and primes
other than 3, 5, 7, 11) is a subset of A363594. We state this
subset claim: every `2^j` with `j ≥ 1` and every prime `q ∉ {3, 5, 7, 11}` equals `b(k)/2` for some
`k ≥ 3` with `b(k-1)` and `b(k-2)` odd. (The entry's gloss that the sequence equals this union
is not stated: the data contain `26 = 2 * 13`.) Note `2 = 2^1` is covered either way.

Conventions: `st k` is the list of the first `k + 2` terms of A359804 in order;
`b n = (st n).getD (n - 1) 0` for `n ≥ 1`.
-/

namespace OMA.S_oeis_a363594

/-- The next term of A359804 after the list `L` of previous terms. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m | 0 < m ∧
    sInf {p | p.Prime ∧ ¬ p ∣ L.getD (L.length - 2) 0 * L.getLastD 0} ∣ m ∧ m ∉ L}

/-- The first `k + 2` terms of A359804. -/
noncomputable def st : ℕ → List ℕ
  | 0 => [1, 2]
  | k + 1 => st k ++ [next (st k)]

/-- A359804(n), offset 1. -/
noncomputable def b (n : ℕ) : ℕ := (st n).getD (n - 1) 0

/-- `v` is a term of A363594. -/
def InSeq (v : ℕ) : Prop :=
  ∃ k : ℕ, 3 ≤ k ∧ Odd (b (k - 1)) ∧ Odd (b (k - 2)) ∧ b k = 2 * v

theorem main :
    ∀ v : ℕ, ((∃ j : ℕ, 1 ≤ j ∧ v = 2 ^ j) ∨ (v.Prime ∧ v ∉ ({3, 5, 7, 11} : Finset ℕ))) →
      InSeq v := by
  sorry

end OMA.S_oeis_a363594
