import Mathlib

/-!
# A323628: primes p such that 3 is a primitive root modulo p while 2187 is not

Source: https://oeis.org/A323628
Credit: @Jakeybakeypants

The entry lists the primes p such that 3 is a primitive root modulo p while
2187 = 3^7 is not; equivalently the primes p == 1 (mod 7) having 3 as a
primitive root: 29, 43, 113, 127, 197, 211, ... Comments section:
  According to Artin's conjecture, the number of terms <= N is roughly
  ((6/41)*C)*PrimePi(N), where C is Artin's constant = A005596,
  PrimePi = A000720.

Formalization.
* `artin` is Artin's constant A005596, the absolutely convergent product over
  all primes p of 1 - 1/(p*(p-1)).
* `count N` is the number of terms of the sequence that are <= N: the primes
  p <= N such that 3 has order p - 1 modulo p while 2187 does not. An
  element of Z/pZ is a primitive root exactly when its multiplicative order
  is p - 1.
* `main`: count(N)/PrimePi(N) tends to (6 / 41) * artin, which is the precise
  form of the statement that the number of terms <= N is roughly
  ((6 / 41)*C)*PrimePi(N).
-/

namespace OMA.S_oeis_a323628

open Filter

/-- Artin's constant A005596. -/
noncomputable def artin : ℝ :=
  ∏' p : Nat.Primes, (1 - 1 / (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) - 1)))

/-- The number of terms of A323628 that are at most `N`. -/
noncomputable def count (N : ℕ) : ℕ :=
  Set.ncard {p : ℕ | p ≤ N ∧ p.Prime ∧ orderOf (3 : ZMod p) = p - 1 ∧ orderOf (2187 : ZMod p) ≠ p - 1}

theorem main :
    Tendsto (fun N : ℕ => (count N : ℝ) / (Nat.primeCounting N : ℝ)) atTop
      (nhds ((6 / 41) * artin)) := by
  sorry

end OMA.S_oeis_a323628
