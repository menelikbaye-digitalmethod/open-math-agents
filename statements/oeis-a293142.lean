import Mathlib

/-!
# OEIS A293142: largest nonrepunit base-n circular prime (conjectured)

Source: https://oeis.org/A293142
Credit: Sudharsan Rajendiran

A293142 (offset 3; data 7, 1013, 3121, 211 for n = 3, 4, 5, 6) lists the largest nonrepunit base-`n`
circular prime. A circular prime is a prime such that all numbers produced by cyclic permutations of
its digits are also prime. Felix Fröhlich (Oct 2017) found these terms by a search up to 12 base-`n`
digits and conjectured that they are the maximal nonrepunit circular primes for these bases.

We state: for `n = 3, 4, 5, 6` the listed value is the greatest element of the set of nonrepunit
base-`n` circular primes.

Conventions: the base-`n` digits of `p` are `Nat.digits n p` (little-endian); its cyclic permutations
are the numbers `Nat.ofDigits n (l.rotate i)` for `i < l.length` (rotating the little-endian list gives
the same set of cyclic permutations). A repunit is a number all of whose base-`n` digits equal 1.
-/

namespace OMA.S_oeis_a293142

/-- `p` is a base-`n` circular prime: every cyclic permutation of its digits is prime. -/
def IsCircPrime (n p : ℕ) : Prop :=
  ∀ i : ℕ, i < (Nat.digits n p).length → (Nat.ofDigits n ((Nat.digits n p).rotate i)).Prime

/-- The nonrepunit base-`n` circular primes. -/
def S (n : ℕ) : Set ℕ :=
  {p | p.Prime ∧ IsCircPrime n p ∧ ¬ ∀ d ∈ Nat.digits n p, d = 1}

theorem main : IsGreatest (S 3) 7 ∧ IsGreatest (S 4) 1013 ∧ IsGreatest (S 5) 3121 ∧
    IsGreatest (S 6) 211 := by
  sorry

end OMA.S_oeis_a293142
