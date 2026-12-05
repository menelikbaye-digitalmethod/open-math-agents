import Mathlib

/-!
# OEIS A133954: evil minus odious multiples of the n-th prime below 2^p

Source: https://oeis.org/A133954
Credit: Sudharsan Rajendiran

A133954(n) is the number of nonnegative evil multiples of `p = prime(n)` below `2^p` minus the
number of odious ones (evil: even number of 1-bits; odious: odd number of 1-bits). Shevelev
proved: (1) if 2 is a primitive root of `p` (A001122) then a(n) = p; (2) if 2 is a semiprimitive
root of `p` (A139035: primes `p ≡ 3 (mod 4)` with primitive root `-2`) then a(n) = -p. The entry
conjectures, from Gerbicz's calculations up to a(46), that the converse statements are true as
well, which is what we state: if a(n) = p then 2 is a primitive root of `p`, and if a(n) = -p
then `p ≡ 3 (mod 4)` and `-2` is a primitive root of `p`.

Conventions: we index by the prime `p` itself; the number of 1-bits of `m` is the number of digits
1 in `Nat.digits 2 m`; a primitive root `g` of `p` means `orderOf (g : ZMod p) = p - 1`.
-/

namespace OMA.S_oeis_a133954

/-- The number of 1-bits in the binary expansion of `m`. -/
def popcount (m : ℕ) : ℕ := (Nat.digits 2 m).count 1

/-- A133954 at the prime `p`: evil minus odious multiples of `p` in `[0, 2^p)`. -/
def D (p : ℕ) : ℤ :=
  (((Finset.range (2 ^ p)).filter (fun m => p ∣ m ∧ Even (popcount m))).card : ℤ) -
    (((Finset.range (2 ^ p)).filter (fun m => p ∣ m ∧ ¬ Even (popcount m))).card : ℤ)

/-- Conjecture (A133954): the converses of Shevelev's two statements hold. -/
theorem main : ∀ p : ℕ, p.Prime →
    (D p = p → orderOf (2 : ZMod p) = p - 1) ∧
    (D p = -(p : ℤ) → p % 4 = 3 ∧ orderOf (-2 : ZMod p) = p - 1) := by
  sorry

end OMA.S_oeis_a133954
