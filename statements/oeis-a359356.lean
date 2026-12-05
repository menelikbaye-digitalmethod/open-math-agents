import Mathlib

/-!
# OEIS A359356: a(n-1) + a(n) has only digits also in a(n)

Source: https://oeis.org/A359356
Credit: Sudharsan Rajendiran

A359356 is the lexicographically earliest sequence of distinct nonnegative integers, with
a(0) = 0, such that every decimal digit of a(n-1) + a(n) is also a digit of a(n). It is
conjectured (in the OEIS entry) to be a permutation of the nonnegative integers.

Conventions: following the OEIS Python program, the sequence is built greedily: each new term is
the least nonnegative integer not used so far such that every decimal digit of its sum with the
previous term occurs among its own decimal digits. Decimal digit lists are `Nat.digits 10`, except
that `0` is given the digit list `[0]` (as in its decimal string). `terms k` is the list of the first
`k + 1` terms, newest first, and `a n` is its head. The permutation conjecture is
`Function.Bijective a`.
-/

namespace OMA.S_oeis_a359356

/-- The decimal digits of `x`, with `0` having the single digit `0`. -/
def dstr (x : ℕ) : List ℕ := if x = 0 then [0] else Nat.digits 10 x

/-- The next term after the list `l` of previous terms (newest first): the least `t` not in `l`
such that every digit of `t + (newest term)` is a digit of `t`. -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {t : ℕ | t ∉ l ∧ ∀ d ∈ dstr (t + l.headD 0), d ∈ dstr t}

/-- The first `k + 1` terms, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [0]
  | k + 1 => next (terms k) :: terms k

/-- A359356(n). -/
noncomputable def a (n : ℕ) : ℕ := (terms n).headD 0

theorem main : Function.Bijective a := by
  sorry

end OMA.S_oeis_a359356
