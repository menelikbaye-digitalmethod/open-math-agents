import Mathlib

/-!
# Euler exponents of shifts of the modular j-function

Source: https://oeis.org/A305757, conjecture of Seiichi Manyama.
Credit: @RoaringRagnar

The Fourier normalization is j = q⁻¹ + 744 + 196884q + ⋯. Euler's partition
product and the Eisenstein series give qj = E₄³ (∑ p(n)qⁿ)²⁴.
For a unit series with constant coefficient one, the inverse Euler transform
extracts b_d from the product ∏ (1 − q^d)^(-b_d) by removing one factor at a time.
-/

namespace OMA.S_oeis_a305757
open PowerSeries

/-- The nonconstant part of the normalized weight-four Eisenstein series, divided by 240. -/
noncomputable def sigmaSeries : ℤ⟦X⟧ :=
  X * mk (fun n => ((∑ d ∈ (n+1).divisors, d^3 : ℕ) : ℤ))

/-- The partition generating series, including the empty partition. -/
noncomputable def partitions : ℤ⟦X⟧ :=
  mk (fun n => match n with
    | 0 => 1
    | j+1 => (Fintype.card (Nat.Partition (j+1)) : ℤ))

/-- The series q(j + 144k). -/
noncomputable def shiftedJ (k : ℤ) : ℤ⟦X⟧ :=
  (1 + 240*sigmaSeries)^3 * partitions^24 + 144*C k*X

/-- The Euler factor in degree n+1 as a unit, allowing signed exponents. -/
noncomputable def factor (n : ℕ) : (ℤ⟦X⟧)ˣ :=
  (show IsUnit (1-(X:ℤ⟦X⟧)^(n+1)) from isUnit_iff_constantCoeff.mpr (by simp)).unit

/-- Remove the first n Euler factors. -/
noncomputable def remainder (F : ℤ⟦X⟧) : ℕ → ℤ⟦X⟧
  | 0 => F
  | n+1 => let R := remainder F n
           R * ↑((factor n) ^ coeff (n+1) R)

/-- The inverse Euler exponent at positive index n+1. -/
noncomputable def exponent (F : ℤ⟦X⟧) (n : ℕ) : ℤ := coeff (n+1) (remainder F n)

theorem main : ∀ (k : ℤ) (n : ℕ), 24 ∣ exponent (shiftedJ k) n := by
  sorry

end OMA.S_oeis_a305757
