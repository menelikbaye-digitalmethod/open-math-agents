import Mathlib

/-!
# OEIS A358535: 3 does not appear

Source: https://oeis.org/A358535
Credit: @max-otc

Claim: with a(1) = 1 and a(n) the least positive integer k not among a(1..n-1) such that
(T(n) + d(k)) divides (S(n) + k), where S(n) and T(n) are the sums of a(j) and d(a(j)) over j < n, the value 3 never occurs.
Conventions: offset 1, d is the number of divisors, and 'novel' means a positive integer not yet used.
The sequence is built as a list of its first n+1 terms. The step uses sInf, so an empty candidate set would give 0; the OEIS treats the sequence as infinite.
-/

namespace OMA.S_oeis_a358535

/-- Number of divisors d(k). -/
def d (k : ℕ) : ℕ := (Nat.divisors k).card

/-- Next term given the list of previous terms: least novel positive k with (T + d k) ∣ (S + k). -/
noncomputable def step (l : List ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ k ∉ l ∧ ((l.map d).sum + d k) ∣ (l.sum + k)}

/-- seqList n is the list a(1), ..., a(n+1). -/
noncomputable def seqList : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => seqList n ++ [step (seqList n)]

/-- The sequence a(n), n ≥ 1. -/
noncomputable def a (n : ℕ) : ℕ := (seqList (n - 1)).getD (n - 1) 0

theorem main : ∀ n : ℕ, 1 ≤ n → a n ≠ 3 := by
  sorry

end OMA.S_oeis_a358535
