import Mathlib

/-!
# OEIS A353408: least new prime making the sum with the previous term a semiprime

Source: https://oeis.org/A353408
Credit: Sudharsan Rajendiran

A353408 starts with a(1) = 2, and for n >= 2, a(n) is the least prime not among the earlier terms
such that a(n) + a(n-1) is a semiprime. Robert Israel stated (Mar 04 2023) that a(n) == 11 (mod 12)
for n >= 4, and conjectured that every prime == 11 (mod 12) occurs in the sequence. We state both
claims as a conjunction.

Conventions: a semiprime is a natural number whose prime factor list (with multiplicity) has length
2. `terms k` is the list of the first k+1 terms, newest first; the least new prime is an `sInf` over
ℕ (if no such prime existed it would be 0, which the second claim rules out). `a 0` is junk (offset 1).
-/

namespace OMA.S_oeis_a353408

/-- The least prime not in `l` whose sum with the newest term of `l` is a semiprime. -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | m.Prime ∧ m ∉ l ∧ (l.headD 0 + m).primeFactorsList.length = 2}

/-- `terms k` lists a(k+1), a(k), ..., a(1) (newest first). -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2]
  | k + 1 => next (terms k) :: terms k

/-- A353408(n) for n >= 1. -/
noncomputable def a (n : ℕ) : ℕ := (terms (n - 1)).headD 0

theorem main :
    (∀ n : ℕ, 4 ≤ n → a n % 12 = 11) ∧
      (∀ p : ℕ, p.Prime → p % 12 = 11 → ∃ n : ℕ, 1 ≤ n ∧ a n = p) := by
  sorry

end OMA.S_oeis_a353408
