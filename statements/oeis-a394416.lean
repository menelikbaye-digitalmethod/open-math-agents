import Mathlib

/-!
# OEIS A394416: greatest smaller unused term sharing a factor, with new rad of adjacent products

Source: https://oeis.org/A394416
Credit: Sudharsan Rajendiran

A394416: `a(1) = 1`, `a(2) = 2`; for `n > 2`, `a(n)` is the greatest unused number `< a(n-1)`
such that it shares a factor with `a(n-1)` while `rad(a(n) a(n-1))` has not previously occurred as
the rad value of the product of adjacent terms, where `rad(k) = A007947(k)`. If no such number
exists then `a(n)` is the smallest number `> a(n-1)` satisfying the same criteria. The sequence is
conjectured to be a permutation of the positive numbers (Scott R. Shannon, Mar 2026); this is
what we state. (The fixed points found in the first `10^6` terms are an observation only.)

Conventions: `rad k = ∏ p ∈ k.primeFactors, p`. `terms k = [a(k+2), ..., a(1)]` (newest first).
The rad values that have occurred are those of all adjacent products among the terms so far,
`adjRads l` (this includes `rad(a(1) a(2)) = 2`, which is what makes `a(3) = 6` in the data).
`next l` is the `sSup` of the admissible numbers below the head `h` of `l` if there is one, and
otherwise the `sInf` of the admissible numbers above `h` (such a number always exists, e.g. `h q`
for a large prime `q`). The permutation claim is `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`
(offset 1; `a 0` is a junk value).
-/

namespace OMA.S_oeis_a394416

/-- The squarefree kernel A007947. -/
def rad (k : ℕ) : ℕ := ∏ p ∈ k.primeFactors, p

/-- The rad values of the products of adjacent entries of `l`. -/
def adjRads (l : List ℕ) : List ℕ := (l.zip l.tail).map fun x => rad (x.1 * x.2)

/-- `m` is admissible after the terms `l` (newest first, head `h`): positive, unused, sharing a
factor with `h`, and `rad(m h)` not among the previous adjacent rad values. -/
def Admissible (l : List ℕ) (m : ℕ) : Prop :=
  0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (l.headD 0) ∧ rad (m * l.headD 0) ∉ adjRads l

open Classical in
/-- The next term after the terms `l` (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  if ∃ m, m < l.headD 0 ∧ Admissible l m then sSup {m | m < l.headD 0 ∧ Admissible l m}
  else sInf {m | l.headD 0 < m ∧ Admissible l m}

/-- `terms k = [a(k+2), ..., a(2), a(1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A394416(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

theorem main : Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a394416
