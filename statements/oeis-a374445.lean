import Mathlib

/-!
# OEIS A374445: consecutive terms coprime with primorial squarefree kernel of their product

Source: https://oeis.org/A374445
Credit: Sudharsan Rajendiran

A374445 is the lexicographically earliest sequence of distinct positive integers such that any
pair of consecutive terms are coprime whereas the squarefree kernel of their product is a
primorial (a term of A002110). The entry conjectures that `{a(n) : n ≥ 2}` is a permutation of
A047228, the numbers congruent to 2, 3 or 4 mod 6. We state: `a` maps `{n | n ≥ 2}` bijectively
onto `{m | m % 6 ∈ {2, 3, 4}}`.

Conventions: indexed from 1 with `a(1) = 1`. The squarefree kernel is `rad m = ∏ p ∈ m.primeFactors, p`;
the primorials are `primorial k` (product of the primes `≤ k`), including `1`. Since every finite
prefix can always be continued (there are infinitely many admissible next terms), the
lexicographically earliest sequence is the greedy one: each term is the least positive integer
not used before that satisfies the conditions with the previous term.
-/

namespace OMA.S_oeis_a374445

/-- The squarefree kernel of `m`. -/
def rad (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

/-- `m` is a primorial (A002110). -/
def IsPrimorial (m : ℕ) : Prop := ∃ k : ℕ, primorial k = m

/-- The next term after the list `l` (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {v : ℕ | 0 < v ∧ v ∉ l ∧ Nat.Coprime v (l.headD 0) ∧ IsPrimorial (rad (v * l.headD 0))}

/-- `terms k = [a(k+1), ..., a(1)]`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => next (terms k) :: terms k

/-- A374445(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms (n - 1)).headD 0

/-- Conjecture: `{a(n) : n ≥ 2}` is a permutation of A047228 (numbers congruent to 2, 3, 4 mod 6). -/
theorem main : Set.BijOn a {n : ℕ | 2 ≤ n} {m : ℕ | m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4} := by
  sorry

end OMA.S_oeis_a374445
