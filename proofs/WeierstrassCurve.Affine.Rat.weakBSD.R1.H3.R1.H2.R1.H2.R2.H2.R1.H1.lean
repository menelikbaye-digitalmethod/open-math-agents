import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R2_H2_R1

/-!
# From bounded residues to arbitrary integer entries in the modularity transformation law

Direct proof of `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H2.R2.H2.R1.H1`:
1. Invariance under `(A, B, C, D) ↦ (-A, -B, -C, -D)` reduces WLOG to `C > 0`, giving `C = (c : ℕ)`.
2. Taking `a = (A % c).toNat` and `d = (D % c).toNat` gives `a, d < c` and `a * d ≡ 1 [MOD c]`
   from `A * D - B * C = 1`.
3. Since `A / c - a / c` and `-D / c - (-d / c)` are integers, `ℤ`-periodicity of
   `z ↦ exp (2 * π * I * n * z)` identifies the two vertical-line series termwise.
-/

open Complex

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R2_H2_R1.H1 := by
  intro h E _
  obtain ⟨N, hN, hlaw⟩ := h E
  refine ⟨N, hN, fun A B C D hdet hNC hC t ht ↦ ?_⟩
  wlog hCp : 0 < C generalizing A B C D
  · simpa [neg_div, div_neg] using
      this (-A) (-B) (-C) (-D) (by linear_combination hdet) (dvd_neg.mpr hNC)
        (neg_ne_zero.mpr hC) (by omega)
  lift C to ℕ using hCp.le
  have hc : 0 < C := by exact_mod_cast hCp
  have hcR : (C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hmodZ (X : ℤ) : ((X % (C : ℤ)).toNat : ℤ) = X % C :=
    Int.toNat_of_nonneg (Int.emod_nonneg X (by omega))
  have hlt (X : ℤ) : (X % (C : ℤ)).toNat < C := by have := Int.emod_lt_of_pos X hCp; omega
  have hdiv (X : ℤ) : (X : ℝ) / C = ((X % (C : ℤ)).toNat : ℝ) / C + ((X / (C : ℤ) : ℤ) : ℝ) := by
    field_simp
    exact_mod_cast ((hmodZ X).symm ▸ (Int.emod_add_mul_ediv X C).symm :
      X = (X % (C : ℤ)).toNat + C * (X / C))
  have hmod : (A % (C : ℤ)).toNat * (D % (C : ℤ)).toNat ≡ 1 [MOD C] := by
    rw [← Int.natCast_modEq_iff, Nat.cast_mul, hmodZ, hmodZ]
    exact ((Int.mod_modEq A C).mul (Int.mod_modEq D C)).trans
      (Int.modEq_iff_dvd.mpr ⟨-B, by linear_combination -hdet⟩)
  have shift (n : ℕ) (x y : ℝ) (k : ℤ) (hxy : x = y + k) (w : ℂ) :
      exp (2 * Real.pi * I * n * (x + w)) = exp (2 * Real.pi * I * n * (y + w)) := by
    rw [hxy, ofReal_add, ofReal_intCast,
      show 2 * (Real.pi : ℂ) * I * n * (y + k + w) =
        2 * Real.pi * I * n * (y + w) + ((n * k : ℤ) : ℂ) * (2 * Real.pi * I) by push_cast; ring,
      exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  have e2 : -(D : ℝ) / C = -((D % (C : ℤ)).toNat : ℝ) / C + ((-(D / (C : ℤ)) : ℤ) : ℝ) := by
    rw [neg_div, hdiv D]; push_cast; ring
  simpa only [Int.cast_natCast, shift _ _ _ _ (hdiv A), shift _ _ _ _ e2] using
    hlaw C hc (Int.ofNat_dvd.mp hNC) _ _ (hlt A) (hlt D) hmod t ht
