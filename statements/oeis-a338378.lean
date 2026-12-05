import Mathlib

/-!
# OEIS A338378: least new semiprime making the sum with the previous term a brilliant number

Source: https://oeis.org/A338378
Credit: Sudharsan Rajendiran

A338378 starts with a(1) = 4, and for n >= 2, a(n) is the smallest semiprime that is not an earlier
term such that a(n-1) + a(n) is a brilliant semiprime (A078972: a product of two primes with the same
number of decimal digits). Robert Israel (Aug 11 2026) noted that a(n) == n (mod 2) for n >= 2 and
conjectured that the sequence is a permutation of the semiprimes. We state both as a conjunction;
the permutation claim is `Set.BijOn a {n | 1 ≤ n} {semiprimes}`.

Conventions: a semiprime is a natural number whose prime factor list (with multiplicity) has length
2. `terms k` is the list of the first k+1 terms, newest first; the least new semiprime is an `sInf`
over ℕ. `a 0` is junk (offset 1).
-/

namespace OMA.S_oeis_a338378

/-- Semiprimes: numbers with exactly two prime factors counted with multiplicity. -/
def IsSemiprime (m : ℕ) : Prop := m.primeFactorsList.length = 2

/-- Brilliant numbers (A078972): products of two primes with the same number of decimal digits. -/
def IsBrilliant (m : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p * q ∧ (Nat.digits 10 p).length = (Nat.digits 10 q).length

/-- The least semiprime not in `l` whose sum with the newest term of `l` is brilliant. -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | IsSemiprime m ∧ m ∉ l ∧ IsBrilliant (l.headD 0 + m)}

/-- `terms k` lists a(k+1), a(k), ..., a(1) (newest first). -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [4]
  | k + 1 => next (terms k) :: terms k

/-- A338378(n) for n >= 1. -/
noncomputable def a (n : ℕ) : ℕ := (terms (n - 1)).headD 0

theorem main :
    (∀ n : ℕ, 2 ≤ n → a n % 2 = n % 2) ∧
      Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | IsSemiprime m} := by
  sorry

end OMA.S_oeis_a338378
