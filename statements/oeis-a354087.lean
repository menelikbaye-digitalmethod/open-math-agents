import Mathlib

/-!
# OEIS A354087: EKG-like sequence with a single common 1-bit

Source: https://oeis.org/A354087
Credit: Sudharsan Rajendiran

A354087: a(1) = 1; for n > 1, a(n) is the smallest positive number that has not yet appeared,
shares a factor with a(n-1), and whose binary expansion has exactly one 1-bit in common with the
binary expansion of a(n-1). Scott R. Shannon conjectures that the sequence is a permutation of the
positive integers.

Conventions: since no number shares a factor greater than 1 with a(1) = 1, the data of the entry
has a(2) = 3 (the least number with a single 1-bit in common with 1, other than 1); we take
a(1) = 1, a(2) = 3 as the initial terms, and the rule for all n ≥ 3, which reproduces the listed
data. Sharing a factor means `1 < Nat.gcd k a(n-1)`; the number of common 1-bits is the number of
1-bits of the bitwise and `k &&& a(n-1)`, counted as the number of digits 1 in `Nat.digits 2`.
`a 0 = 0` is a placeholder outside the offset.
-/

namespace OMA.S_oeis_a354087

/-- The number of 1-bits in the binary expansion of `m`. -/
def popcount (m : ℕ) : ℕ := (Nat.digits 2 m).count 1

/-- The term following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ k ∉ l ∧ 1 < Nat.gcd k (l.headD 0) ∧ popcount (k &&& l.headD 0) = 1}

/-- The first `k + 2` terms of A354087, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [3, 1]
  | k + 1 => next (terms k) :: terms k

/-- A354087(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms n).reverse.getD (n - 1) 0

/-- Conjecture (A354087): the sequence is a permutation of the positive integers. -/
theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a354087
