import Mathlib

/-!
# OEIS A131658: the maximal integral exponent for the Dwork–Kontsevich series

Source: https://oeis.org/A131658
Reference: Krattenthaler and Rivoal, https://arxiv.org/abs/0709.1432,
Theorem 4 and Remarks 3(c).
Credit: @shingokmg

The conjectural maximum is `N! * Ω_N`, with `Ω_N` given by formula (1.10) of the
paper. Theorem 4 proves integrality for this exponent. The remarks conjecture
optimality and give a sufficient conjecture about the valuations of `H_N - 1`.

The maximum is posed for `N ≥ 2` as in the paper. At `N = 1`, the numerator
series is zero, so every positive exponent gives integral coefficients.
-/

namespace OMA.S_oeis_a131658

noncomputable def factorialRatio (n j : ℕ) : ℚ :=
  ((n * j).factorial : ℚ) / (j.factorial : ℚ) ^ n

noncomputable def A (n : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk (factorialRatio n)

noncomputable def B (n : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun j => factorialRatio n j * (harmonic (n * j) - harmonic j)

/-- `A n` has constant coefficient 1, so its inverse is taken with that unit. -/
noncomputable def quotient (n u : ℕ) : PowerSeries ℚ :=
  PowerSeries.C ((u : ℚ)⁻¹) * (B n * PowerSeries.invOfUnit (A n) 1)

/-- The exponent has zero constant coefficient, so only powers through `m` contribute. -/
noncomputable def expCoeff (n u m : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (m + 1), PowerSeries.coeff m (quotient n u ^ j) / (j.factorial : ℚ)

def integralCoefficients (n u : ℕ) : Prop :=
  ∀ m : ℕ, ∃ z : ℤ, expCoeff n u m = (z : ℚ)

/-- Used only for prime `p`. The congruences encode `n ≡ ±1 (mod p)`. -/
noncomputable def omega (p n : ℕ) : ℤ :=
  if 3 ≤ padicValRat p (harmonic (p - 1)) ∨ n % p = 1 ∨ (n + 1) % p = 0 then 1 else 0

noncomputable def omegaFactor (n : ℕ) : ℚ :=
  ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime,
    (p : ℚ) ^ min (2 + omega p n) (padicValRat p (harmonic n - 1))

theorem main :
    ∀ n : ℕ, 2 ≤ n → ∃ u : ℕ,
      (u : ℚ) = (n.factorial : ℚ) * omegaFactor n ∧
        IsGreatest {b : ℕ | 0 < b ∧ integralCoefficients n b} u := by
  sorry

end OMA.S_oeis_a131658
