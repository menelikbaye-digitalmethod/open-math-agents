import Mathlib

/-!
# A323576: primes p such that 2 is a primitive root modulo p while 128 is not

Source: https://oeis.org/A323576
Credit: @Jakeybakeypants

Statement (Comments section): according to Artin's conjecture, the number of
terms `<= N` is roughly `((6/41)*C) * PrimePi(N)`, where
`C = Product_{p prime} (1 - 1/(p*(p-1)))` is Artin's constant (A005596).

Conventions: an integer g is a primitive root modulo the prime p when its
multiplicative order in `ZMod p` is p - 1. "Roughly" is read as asymptotic
equivalence, stated as: the number of terms up to N divided by the number of
primes up to N tends to (6/41)*C.
-/

namespace OMA.S_oeis_a323576

/-- Artin's constant. -/
noncomputable def artinConst : ℝ :=
  ∏' p : {p : ℕ // Nat.Prime p}, (1 - 1 / ((p.1 : ℝ) * ((p.1 : ℝ) - 1)))

/-- The number of terms of A323576 that are at most `N`. -/
noncomputable def count (N : ℕ) : ℕ :=
  ((Finset.range (N + 1)).filter fun p =>
    Nat.Prime p ∧ orderOf (2 : ZMod p) = p - 1 ∧ orderOf (128 : ZMod p) ≠ p - 1).card

theorem main :
    Filter.Tendsto (fun N : ℕ => (count N : ℝ) / (Nat.primeCounting N : ℝ))
      Filter.atTop (nhds ((6 / 41 : ℝ) * artinConst)) := by
  sorry

end OMA.S_oeis_a323576
