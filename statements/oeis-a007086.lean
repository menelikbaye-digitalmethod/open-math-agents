import Mathlib

/-!
# OEIS A007086: next term is uniquely the sum of 3 earlier terms

Source: https://oeis.org/A007086
Credit: Sudharsan Rajendiran

A007086: `a(1) = 1, a(2) = 2, a(3) = 3`, and for `n > 3`, `a(n)` is the least number that is not an
earlier term and is the sum of three distinct earlier terms in exactly one way. Alois P. Heinz
conjectured (Jan 2011, verified for `n ≤ 1100`) the g.f.
`(22x^18 - 21x^17 + x^16 - 2x^13 - 7x^12 - 15x^9 + 2x^8 + 2x^7 - 2x^5 - 2x^4 - x^3 - x^2 - x) / (-x^4 + x^3 + x - 1)`.
We state it as an identity of formal power series over `ℤ` with the denominator multiplied across.
The offset is 1, so the series is `Sum_{n>=1} a(n) x^n` (coefficient `0` at `n = 0`).

Conventions: the terms are distinct, so the earlier terms form a `Finset ℕ`; a representation is a
3-element subset of that finset (unordered, distinct summands), and being a new term means not
belonging to the finset (this follows the OEIS Mathematica program). Every such sum is at most
three times the largest earlier term, so candidates are searched below that bound.
-/

namespace OMA.S_oeis_a007086

/-- The next term after the finite set `s` of earlier terms: the least `m` not in `s` that is the
sum of exactly one 3-element subset of `s` (or `0` if there is none, which never happens here). -/
def nextTerm (s : Finset ℕ) : ℕ :=
  let cands := (Finset.range (3 * s.sup id + 1)).filter
    (fun m => m ∉ s ∧ ((s.powersetCard 3).filter (fun t => t.sum id = m)).card = 1)
  if h : cands.Nonempty then cands.min' h else 0

/-- `terms k` is the set of the first `k + 3` terms of A007086. -/
def terms : ℕ → Finset ℕ
  | 0 => {1, 2, 3}
  | k + 1 => insert (nextTerm (terms k)) (terms k)

/-- A007086(n) for `n ≥ 1` (offset 1): `a n = n` for `n ≤ 3`, and `a (k + 4)` is the next term
after the first `k + 3` terms. (`a 0 = 0` is a placeholder outside the offset.) -/
def a (n : ℕ) : ℕ :=
  if n ≤ 3 then n else nextTerm (terms (n - 4))

open PowerSeries in
theorem main :
    (PowerSeries.mk fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) * (-X ^ 4 + X ^ 3 + X - 1) =
      22 * X ^ 18 - 21 * X ^ 17 + X ^ 16 - 2 * X ^ 13 - 7 * X ^ 12 - 15 * X ^ 9 + 2 * X ^ 8
        + 2 * X ^ 7 - 2 * X ^ 5 - 2 * X ^ 4 - X ^ 3 - X ^ 2 - X := by
  sorry

end OMA.S_oeis_a007086
