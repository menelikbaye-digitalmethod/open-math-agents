import Mathlib

/-!
# Discriminants of the iterated quadratic fields

Clark Kimberling's A260457 uses the seed 3. A260481 and A260844 use 1 and 5.
We state the divisibility for every positive odd seed, including the zeroth step
whose initial field is ℚ.
https://oeis.org/A260457  https://oeis.org/A260481  https://oeis.org/A260844
-/

namespace OMA.S_oeis_a260457

noncomputable def x (r : ℕ) : ℕ → ℝ
  | 0 => r
  | n + 1 => (x r n + Real.sqrt ((x r n)^2 + 4)) / 2

noncomputable def K (r n : ℕ) : IntermediateField ℚ ℝ :=
  IntermediateField.adjoin ℚ {x r n}

noncomputable instance (r n : ℕ) : NumberField (K r n) where
  to_finiteDimensional := by
    apply IntermediateField.adjoin.finiteDimensional
    induction n with
    | zero => exact isIntegral_natCast r
    | succ n ih =>
      have hs : IsIntegral ℚ (Real.sqrt ((x r n)^2 + 4)) := by
        apply IsIntegral.of_pow (n := 2) (by decide)
        rw [Real.sq_sqrt (by positivity)]
        exact (ih.pow 2).add (isIntegral_natCast 4)
      rw [x, div_eq_mul_inv]
      apply (ih.add hs).mul
      simpa only [map_inv₀, map_ofNat] using
        (isIntegral_algebraMap (R := ℚ) (A := ℝ) (x := (2 : ℚ)⁻¹))

theorem main : ∀ r : ℕ, Odd r → ∀ n : ℕ,
    NumberField.discr (K r n) ^ 2 ∣ NumberField.discr (K r (n+1)) := by
  sorry

end OMA.S_oeis_a260457
