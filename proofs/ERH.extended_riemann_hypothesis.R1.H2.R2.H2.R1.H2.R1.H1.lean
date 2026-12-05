import OMAReductions.R_ERH_extended_riemann_hypothesis_R1_H2_R2_H2_R1_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `ERH.extended_riemann_hypothesis.R1.H2.R2.H2.R1.H2.R1.H1`

Derives the real-part and squared-modulus inequalities for the rational grid points inside the
effective radius bound `(q + 1) / (2 * q - 1)`.
-/

theorem OMA.solution : OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro q D j k hq hD v hrad
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hDne : (D : ℝ) ≠ 0 := hDR.ne'
  have hden : (0 : ℝ) < 2 * (q : ℝ) - 1 := by linarith
  have hnorm_nonneg : 0 ≤ ‖v‖ := norm_nonneg v
  have hlin : (2 * (q : ℝ) - 1) * ‖v‖ ≤ (q : ℝ) + 1 := (le_div_iff₀' hden).mp hrad
  have hre : -‖v‖ ≤ (j : ℝ) / (D : ℝ) := (abs_le.mp (Complex.abs_re_le_norm v)).1
  have hsq : ‖v‖ ^ 2 = ((j : ℝ) / (D : ℝ)) ^ 2 + ((k : ℝ) / (D : ℝ)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change ((j : ℝ) / (D : ℝ)) * ((j : ℝ) / (D : ℝ)) +
      ((k : ℝ) / (D : ℝ)) * ((k : ℝ) / (D : ℝ)) = _
    ring
  have hprod : (‖v‖ + 1) * ((2 * (q : ℝ) - 1) * ‖v‖ - ((q : ℝ) + 1)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have hq2 : 0 ≤ ((q : ℝ) - 2) * ((j : ℝ) / (D : ℝ) + ‖v‖) :=
    mul_nonneg (by linarith) (by linarith)
  have hcomb_eq :
      ((q : ℝ) + 1) + ((q : ℝ) - 2) * ((j : ℝ) / (D : ℝ)) - (2 * (q : ℝ) - 1) * ‖v‖ ^ 2 =
      ((q : ℝ) - 2) * ((j : ℝ) / (D : ℝ) + ‖v‖) -
        (‖v‖ + 1) * ((2 * (q : ℝ) - 1) * ‖v‖ - ((q : ℝ) + 1)) := by
    ring
  have hcomb : 0 ≤ ((q : ℝ) + 1) + ((q : ℝ) - 2) * ((j : ℝ) / (D : ℝ)) -
      (2 * (q : ℝ) - 1) * (((j : ℝ) / (D : ℝ)) ^ 2 + ((k : ℝ) / (D : ℝ)) ^ 2) := by
    rw [← hsq, hcomb_eq]
    linarith
  have hD2 : (0 : ℝ) < (D : ℝ) ^ 2 := sq_pos_of_pos hDR
  have hscaled : 0 ≤ (D : ℝ) ^ 2 * (((q : ℝ) + 1) + ((q : ℝ) - 2) * ((j : ℝ) / (D : ℝ)) -
      (2 * (q : ℝ) - 1) * (((j : ℝ) / (D : ℝ)) ^ 2 + ((k : ℝ) / (D : ℝ)) ^ 2)) :=
    mul_nonneg hD2.le hcomb
  have hmul1 : (D : ℝ) ^ 2 * ((j : ℝ) / (D : ℝ)) = (D : ℝ) * (j : ℝ) := by
    rw [sq, mul_assoc, mul_div_cancel₀ _ hDne]
  have hmul2 : (D : ℝ) ^ 2 * ((j : ℝ) / (D : ℝ)) ^ 2 = (j : ℝ) ^ 2 := by
    rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hDne)]
  have hmul3 : (D : ℝ) ^ 2 * ((k : ℝ) / (D : ℝ)) ^ 2 = (k : ℝ) ^ 2 := by
    rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hDne)]
  have hident :
      (D : ℝ) ^ 2 * (((q : ℝ) + 1) + ((q : ℝ) - 2) * ((j : ℝ) / (D : ℝ)) -
        (2 * (q : ℝ) - 1) * (((j : ℝ) / (D : ℝ)) ^ 2 + ((k : ℝ) / (D : ℝ)) ^ 2)) =
      (((q : ℤ) * ((D : ℤ) ^ 2 + (D : ℤ) * j - 2 * (j ^ 2 + k ^ 2)) +
        ((D : ℤ) - j) ^ 2 + k ^ 2 : ℤ) : ℝ) := by
    have h1 : (D : ℝ) ^ 2 * (((q : ℝ) + 1) + ((q : ℝ) - 2) * ((j : ℝ) / (D : ℝ)) -
        (2 * (q : ℝ) - 1) * (((j : ℝ) / (D : ℝ)) ^ 2 + ((k : ℝ) / (D : ℝ)) ^ 2)) =
      (D : ℝ) ^ 2 * ((q : ℝ) + 1) + ((q : ℝ) - 2) * ((D : ℝ) ^ 2 * ((j : ℝ) / (D : ℝ))) -
        (2 * (q : ℝ) - 1) * ((D : ℝ) ^ 2 * ((j : ℝ) / (D : ℝ)) ^ 2 +
          (D : ℝ) ^ 2 * ((k : ℝ) / (D : ℝ)) ^ 2) := by
      ring
    rw [h1, hmul1, hmul2, hmul3]
    push_cast
    ring
  rw [hident] at hscaled
  exact_mod_cast hscaled
