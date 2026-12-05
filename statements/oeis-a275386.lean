import Mathlib

/-!
# OEIS A275386: concatenating |a(n) - a(n+1)| and a(n+1) gives a prime

Source: https://oeis.org/A275386
Credit: Sudharsan Rajendiran

A275386: the concatenation of `|a(n) - a(n+1)|` and `a(n+1)` is prime, and the terms are distinct.
The sequence starts with `a(1) = 1` and is always extended with the smallest positive integer not yet
present that does not lead to a contradiction. Eric Angelini and Jean-Marc Falcoz (Nov 2016)
conjecture that this sequence is a permutation of the odd integers not ending with the digit 5.

Conventions: the concatenation of decimal numbers `d` and `m` is `d * 10 ^ (digits of m) + m`.
The extension rule is formalized greedily: the next term is the least positive `m` not yet present with
`cat |x - m| m` prime, where `x` is the last term (this reproduces all listed data). `terms k` is the
list `[a(k+1), ..., a(1)]` (newest first). The offset is 1; the value at `n = 0` is junk and is
excluded.
-/

namespace OMA.S_oeis_a275386

/-- Decimal concatenation of `d` and `m`. -/
def cat (d m : ℕ) : ℕ := d * 10 ^ (Nat.digits 10 m).length + m

/-- The next term after the newest-first list `L`. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ L ∧ (cat (Int.natAbs ((L.headD 0 : ℤ) - m)) m).Prime}

/-- `terms k = [a(k+1), ..., a(1)]`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => next (terms k) :: terms k

/-- A275386(n), for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms (n - 1)).headD 0

/-- The sequence is a permutation of the odd positive integers not ending with the digit 5. -/
theorem main :
    Set.BijOn a {n : ℕ | 1 ≤ n} {n : ℕ | n % 2 = 1 ∧ n % 10 ≠ 5} := by
  sorry

end OMA.S_oeis_a275386
