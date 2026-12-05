import Mathlib

/-!
# OEIS A275602: distinct prime concatenations of |a(n) - a(n+1)| and a(n+1)

Source: https://oeis.org/A275602
Credit: Sudharsan Rajendiran

A275602 starts with `a(1) = 1` and is always extended with the smallest positive integer not yet
present such that the concatenation of `|a(n) - a(n+1)|` and `a(n+1)` (in decimal) is prime and
differs from all earlier such concatenations. Eric Angelini and Jean-Marc Falcoz conjecture
(November 2016) that the sequence is a permutation of the odd integers not ending with the digit 5.

Conventions: the decimal concatenation of `d` and `x` is `d * 10 ^ (number of digits of x) + x`
(only used with `x ≥ 1`). The sequence is built greedily: `terms k` is the list
`[a(k+1), ..., a(1)]` (newest first), the concatenations already used are read off consecutive
pairs of that list, and the next term is the least admissible positive integer (`sInf`). The
OEIS phrase that the new term does not lead to a contradiction is realised by this greedy rule,
which reproduces all 5473 terms of the b-file. The conjecture is stated as `Set.BijOn` from the
indices `n ≥ 1` onto the odd numbers whose last decimal digit is not 5 (this also asserts that
the greedy step never runs out of candidates, as the junk value 0 is not odd).
-/

namespace OMA.S_oeis_a275602

/-- Decimal concatenation of `d` followed by `x`. -/
def cat (d x : ℕ) : ℕ := d * 10 ^ (Nat.digits 10 x).length + x

/-- The concatenations already used by the list `l` of terms (newest first). -/
def used (l : List ℕ) : List ℕ :=
  (l.zip l.tail).map fun p => cat (Nat.dist p.2 p.1) p.1

/-- The next term after the list `l` (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {x | 0 < x ∧ x ∉ l ∧ (cat (Nat.dist (l.headD 0) x) x).Prime ∧
    cat (Nat.dist (l.headD 0) x) x ∉ used l}

/-- `terms k = [a(k+1), ..., a(1)]`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => next (terms k) :: terms k

/-- A275602(n) for `n ≥ 1` (the value at `n = 0` is irrelevant). -/
noncomputable def a (n : ℕ) : ℕ := (terms (n - 1)).headD 0

theorem main : Set.BijOn a {n | 1 ≤ n} {m | Odd m ∧ m % 10 ≠ 5} := by
  sorry

end OMA.S_oeis_a275602
