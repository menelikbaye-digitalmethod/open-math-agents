import Mathlib

/-!
# OEIS A357377: least unused number whose difference from the previous term is not a substring

Source: https://oeis.org/A357377
Credit: Sudharsan Rajendiran

A357377: a(0) = 0; for n > 0, a(n) is the smallest positive number not occurring earlier such that
|a(n) - a(n-1)| does not appear in the string concatenation of a(0)..a(n-1).
The entry (Oct 2022) conjectures that the sequence is a permutation of the positive integers, and
states that in the first 200000 terms the only fixed points are 20, 24, 43 and 115 and it is likely
no more exist. Besides these, `a(0) = 0` and `a(1) = 1` are (forced) fixed points not mentioned in
that list; we state the conjecture as: the set of all `n` with `a(n) = n` is
`{0, 1, 20, 24, 43, 115}`, together with the permutation claim (for `a` restricted to `n ≥ 1`).

Conventions: the decimal string of `x` is the list of its decimal digits, most significant first,
with `0` written as `[0]` (`dstr`). The concatenation of the terms so far is the `flatMap` of
`dstr` over them, oldest first, and appearing in it means being a contiguous sublist
(`List.IsInfix`). `terms k` is the list of `a(0), ..., a(k)`, newest first; `next l` is the least
positive `m` not in `l` whose distance to `l.head` is not an infix (it always exists, since the
string is finite). `a n` is the head of `terms n` (offset 0).
-/

namespace OMA.S_oeis_a357377

/-- The decimal digit string of `x`, most significant digit first, with `dstr 0 = [0]`. -/
def dstr (x : ℕ) : List ℕ := if x = 0 then [0] else (Nat.digits 10 x).reverse

/-- The next term after the list `l` of previous terms (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m | 0 < m ∧ m ∉ l ∧
    ¬ List.IsInfix (dstr (Int.natAbs ((m : ℤ) - (l.headD 0 : ℤ)))) (l.reverse.flatMap dstr)}

/-- `terms k` is `[a k, ..., a 1, a 0]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [0]
  | k + 1 => next (terms k) :: terms k

/-- A357377(n). -/
noncomputable def a (n : ℕ) : ℕ := (terms n).headD 0

theorem main :
    Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m} ∧
      {n | a n = n} = ({0, 1, 20, 24, 43, 115} : Set ℕ) := by
  sorry

end OMA.S_oeis_a357377
