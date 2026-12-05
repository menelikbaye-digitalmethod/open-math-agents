import Mathlib

/-!
# A320384: Primes p such that 3/2 is a primitive root modulo p.

Source: https://oeis.org/A320384
Credit: @stoyanov-x

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_oeis_a320384

/-- Artin's constant `product_p (1 - 1 / (p * (p - 1)))`. -/
noncomputable def artinConstant : ℝ :=
  ∏' p : Nat.Primes,
    (1 - 1 / (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) - 1)))

/-- The number of primes `p <= N` for which the residue class `3/2` is a
primitive root modulo `p`.  Restricting to `p >= 5` excludes the primes that
divide the numerator or denominator of `3/2`. -/
noncomputable def sequenceCount (N : ℕ) : ℕ :=
  {p : ℕ |
    5 ≤ p ∧ p ≤ N ∧ p.Prime ∧
      orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹) = p - 1}.ncard

/-- Artin's density conjecture for the rational base `3/2`: the good primes
have asymptotic density the Artin constant among all primes. -/
theorem main :
    Asymptotics.IsEquivalent Filter.atTop
      (fun N : ℕ => (sequenceCount N : ℝ))
      (fun N : ℕ => artinConstant * (Nat.primeCounting N : ℝ)) := by
  sorry

end OMA.S_oeis_a320384

