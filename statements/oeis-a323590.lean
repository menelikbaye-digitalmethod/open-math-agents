import Mathlib

/-!
# A323590: primes p such that 2 is a primitive root modulo p while 8192 is not

Source: https://oeis.org/A323590
Credit: @Jakeybakeypants

The entry lists the primes p such that 2 is a primitive root modulo p while
8192 = 2^13 is not; equivalently the primes p == 1 (mod 13) having 2 as a
primitive root: 53, 131, 443, 547, 677, ... Comments section:
  According to Artin's conjecture, the number of terms <= N is roughly
  ((12/155)*C)*PrimePi(N), where C is Artin's constant = A005596,
  PrimePi = A000720.

Formalization.
* `artin` is Artin's constant A005596, the absolutely convergent product over
  all primes p of 1 - 1/(p*(p-1)).
* `count N` is the number of terms of the sequence that are <= N: the primes
  p <= N such that 2 has order p - 1 modulo p while 8192 does not. An
  element of Z/pZ is a primitive root exactly when its multiplicative order
  is p - 1.
* `main`: count(N)/PrimePi(N) tends to (12 / 155) * artin, which is the precise
  form of the statement that the number of terms <= N is roughly
  ((12 / 155)*C)*PrimePi(N).
-/

namespace OMA.S_oeis_a323590

open Filter

/-- Artin's constant A005596. -/
noncomputable def artin : ℝ :=
  ∏' p : Nat.Primes, (1 - 1 / (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) - 1)))

/-- The number of terms of A323590 that are at most `N`. -/
noncomputable def count (N : ℕ) : ℕ :=
  Set.ncard {p : ℕ | p ≤ N ∧ p.Prime ∧ orderOf (2 : ZMod p) = p - 1 ∧ orderOf (8192 : ZMod p) ≠ p - 1}

theorem main :
    Tendsto (fun N : ℕ => (count N : ℝ) / (Nat.primeCounting N : ℝ)) atTop
      (nhds ((12 / 155) * artin)) := by
  sorry

end OMA.S_oeis_a323590
