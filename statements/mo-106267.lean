import Mathlib

/-!
# Three theorems of Gauss and Hasse on the powers of an odd-square series over F_2

Source: https://mathoverflow.net/questions/106267

Let f = x + x^9 + x^25 + x^49 + ... be the sum of x^((2m+1)^2) over all m >= 0, viewed as a
formal power series over the field with two elements, and for a power series g let S(g) be
the set of primes p for which the coefficient of x^p in g is 1. The post presents three
theorems and asks for elementary proofs:

T1. S(f^3) consists exactly of the primes 3 mod 8, and S(f^5) of the primes 5 mod 8
    (classical, via Fermat's two squares theorem).
T2. S(f^7) consists exactly of the primes 7 mod 16 (via Hasse's work on the class number
    of Q(sqrt(-2p)) and Gauss' count of the representations of 2p as a sum of three squares).
T3. S(f^19) and S(f^21) consist exactly of the primes that are k or k + 8 mod 32,
    respectively.

This file states the three claims.
-/

namespace OMA.S_mo_106267

open Classical in
/-- `f = sum of x^((2m+1)^2)`, the generating series of the odd squares, over the field with
two elements. -/
noncomputable def f : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n => if ∃ m, n = (2 * m + 1) ^ 2 then 1 else 0

/-- The set of primes at which the power series `g` has coefficient 1. -/
def S (g : PowerSeries (ZMod 2)) : Set ℕ :=
  {p | p.Prime ∧ (PowerSeries.coeff p g) = 1}

theorem main :
    (∀ p, p.Prime → (p ∈ S (f ^ 3) ↔ p % 8 = 3)) ∧
    (∀ p, p.Prime → (p ∈ S (f ^ 5) ↔ p % 8 = 5)) ∧
    (∀ p, p.Prime → (p ∈ S (f ^ 7) ↔ p % 16 = 7)) ∧
    (∀ p, p.Prime → (p ∈ S (f ^ 19) ↔ p % 32 = 19 ∨ p % 32 = 27)) ∧
    ∀ p, p.Prime → (p ∈ S (f ^ 21) ↔ p % 32 = 21 ∨ p % 32 = 29) := by
  sorry

end OMA.S_mo_106267
