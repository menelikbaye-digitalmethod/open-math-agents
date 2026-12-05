import Mathlib

/-!
# OEIS A185104: primes such that swapping any pair of digits gives a prime

Source: https://oeis.org/A185104
Credit: Sudharsan Rajendiran

A185104 lists the primes (with at least two decimal digits) such that swapping any pair of their
digits again gives a prime. The listed terms are 11, 13, ..., 991, 3911. Jaroslav Krizek
conjectured (Dec 2012) that the next terms are the repunits `R19 = (10^19 - 1)/9` and
`R23 = (10^23 - 1)/9`. We state this as: the terms `n` with `3911 < n ≤ R23` are exactly
`R19` and `R23`.

Conventions: the digits of `n` are `L = Nat.digits 10 n` (least significant first); swapping the
digits at positions `i` and `j` gives `Nat.ofDigits 10` of the list `k ↦ L[swap i j k]`. A term has
at least two digits (the OEIS data start at 11; one-digit primes are not listed).
-/

namespace OMA.S_oeis_a185104

/-- The number obtained from `n` by swapping its decimal digits at positions `i` and `j`. -/
def swapDigits (n : ℕ) (i j : Fin (Nat.digits 10 n).length) : ℕ :=
  Nat.ofDigits 10 (List.ofFn fun k => (Nat.digits 10 n).get (Equiv.swap i j k))

/-- `n` is a term of A185104: a prime with at least two digits such that every swap of two of
its digits gives a prime. -/
def IsTerm (n : ℕ) : Prop :=
  n.Prime ∧ 2 ≤ (Nat.digits 10 n).length ∧
    ∀ i j : Fin (Nat.digits 10 n).length, (swapDigits n i j).Prime

/-- The repunit with `k` digits, `(10^k - 1)/9`. -/
def repunit (k : ℕ) : ℕ := (10 ^ k - 1) / 9

theorem main :
    {n : ℕ | 3911 < n ∧ n ≤ repunit 23 ∧ IsTerm n} = {repunit 19, repunit 23} := by
  sorry

end OMA.S_oeis_a185104
