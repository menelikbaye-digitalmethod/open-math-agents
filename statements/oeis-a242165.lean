import Mathlib

/-!
# OEIS A242165: existence of a(n) is the Goldbach conjecture in Fermi-Dirac arithmetic

Source: https://oeis.org/A242165

A242165: "Smallest k>=0, such that n±k are both Fermi-Dirac primes (A050376)."
(The entry writes the sign as plus-slash-minus.)

Comment in the entry: "The existence of a(n)>=0 for all n >= 2 is equivalent to the Goldbach
conjecture in Fermi-Dirac arithmetic (cf. comment in A241927) that every even number >= 4 is a sum
of two terms of A050376 (it is slightly weaker than Goldbach conjecture for primes)."

Conventions.
* A050376 (Fermi-Dirac primes) are the numbers `p^(2^j)` with `p` prime and `j ≥ 0`
  (2, 3, 4, 5, 7, 9, 11, 13, 16, ...): `IsFD`.
* "a(n) exists" is `Exists_a n`: some `k` with `0 ≤ k ≤ n` has `n - k` and `n + k` both
  Fermi-Dirac primes (the bound `k ≤ n` keeps the natural-number subtraction exact; it loses
  nothing because `n - k` must be at least 2). Offset 2, so the range is `n ≥ 2`.
* Data check: with a Boolean test for `IsFD`, the least such `k` for `n = 2..35` was computed with
  `#eval` and equals the 34 DATA terms 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 3, 2, 0, 0, 1, 0, 3, 2,
  3, 0, 1, 0, 3, 2, 3, 0, 1, 0, 9, 4, 3, 6.
* The statement has two parts: the equivalence claimed in the comment, and the parenthetical
  remark read as "the Goldbach conjecture for primes implies the Fermi-Dirac version". Neither
  Goldbach statement is asserted.

Credit: @kristianstoyl
-/

namespace OMA.S_oeis_a242165

/-- Fermi-Dirac primes A050376: numbers of the form `p^(2^j)` with `p` prime and `j ≥ 0`. -/
def IsFD (m : ℕ) : Prop := ∃ p j : ℕ, p.Prime ∧ m = p ^ 2 ^ j

/-- `a(n)` exists: there is `k ≥ 0` such that `n - k` and `n + k` are both Fermi-Dirac primes. -/
def Exists_a (n : ℕ) : Prop := ∃ k : ℕ, k ≤ n ∧ IsFD (n - k) ∧ IsFD (n + k)

/-- Goldbach's conjecture in Fermi-Dirac arithmetic: every even number `≥ 4` is a sum of two
terms of A050376. -/
def FDGoldbach : Prop := ∀ m : ℕ, 4 ≤ m → Even m → ∃ x y : ℕ, IsFD x ∧ IsFD y ∧ m = x + y

/-- Goldbach's conjecture for primes: every even number `≥ 4` is a sum of two primes. -/
def Goldbach : Prop := ∀ m : ℕ, 4 ≤ m → Even m → ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ m = x + y

/-- The existence of `a(n)` for all `n ≥ 2` is equivalent to the Fermi-Dirac Goldbach conjecture,
which is implied by the Goldbach conjecture for primes. -/
theorem main :
    ((∀ n : ℕ, 2 ≤ n → Exists_a n) ↔ FDGoldbach) ∧ (Goldbach → FDGoldbach) := by sorry

end OMA.S_oeis_a242165
