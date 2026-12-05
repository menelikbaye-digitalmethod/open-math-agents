import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-! Absolute convergence from prime-power coefficient bounds and Dirichlet convolution. -/

-- Credit: @parton69 (CurioSAI Lab), Codex, gpt-6.2-sol.

open ArithmeticFunction
open scoped zeta

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
  intro f hf hp s hs
  have bound (n : ℕ) : |(f n : ℝ)| ≤ (sigma 0 n : ℝ) * Real.sqrt n := by
    induction n using Nat.recOnPrimeCoprime with
    | zero => simp
    | prime_pow p k hprime =>
      rw [sigma_zero_apply_prime_pow hprime, Nat.cast_pow, Real.sqrt_eq_rpow,
        ← Real.rpow_natCast_mul (Nat.cast_nonneg p), mul_comm (k : ℝ) (1 / 2),
        Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast, ← Real.sqrt_eq_rpow]
      simpa only [Nat.cast_add, Nat.cast_one] using hp p k hprime
    | coprime m n _ _ hmn hm hn =>
      rw [hf.map_mul_of_coprime hmn, Int.cast_mul, abs_mul,
        isMultiplicative_sigma.map_mul_of_coprime hmn, Nat.cast_mul, Nat.cast_mul,
        Real.sqrt_mul (Nat.cast_nonneg m)]
      calc
        _ ≤ _ * _ := mul_le_mul hm hn (abs_nonneg _) (by positivity)
        _ = _ := by ring
  let g : ℕ → ℂ := fun n ↦ (Real.sqrt n : ℂ)
  have hg : LSeriesSummable g s := by
    rw [LSeriesSummable, ← summable_norm_iff]
    apply (Real.summable_nat_rpow.mpr (by linarith only [hs] :
      (1 / 2 : ℝ) - s.re < -1)).congr
    intro n
    by_cases hn : n = 0
    · subst n
      simp only [Nat.cast_zero, LSeries.term_zero, norm_zero]
      exact Real.zero_rpow (by linarith only [hs])
    · rw [LSeries.norm_term_eq, if_neg hn, Real.rpow_sub (by exact_mod_cast Nat.pos_of_ne_zero hn)]
      simp only [g, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [Real.sqrt_eq_rpow]
  have hcoeff (n : ℕ) : (LSeries.convolution g g) n = (n.divisorsAntidiagonal.card : ℂ) * (Real.sqrt n : ℂ) := by
    rw [LSeries.convolution_def]
    calc
      _ = ∑ _ ∈ n.divisorsAntidiagonal, (Real.sqrt n : ℂ) := by
        apply Finset.sum_congr rfl
        intro a ha
        have he : a.1 * a.2 = n := (Nat.mem_divisorsAntidiagonal.mp ha).1
        simp only [g, ← Complex.ofReal_mul, ← Real.sqrt_mul (Nat.cast_nonneg a.1),
          ← Nat.cast_mul, he]
      _ = _ := by simp [nsmul_eq_mul]
  have hcard (n : ℕ) : n.divisorsAntidiagonal.card = sigma 0 n := by
    rw [← zeta_mul_pow_eq_sigma, pow_zero_eq_zeta, ArithmeticFunction.mul_apply]
    symm
    calc
      _ = ∑ _ ∈ n.divisorsAntidiagonal, (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro p hp
        obtain ⟨hp₁, hp₂⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal hp
        simp [zeta_apply_ne hp₁, zeta_apply_ne hp₂]
      _ = _ := by simp
  rw [LSeriesSummable, ← summable_norm_iff]
  refine (summable_norm_iff.mpr (hg.convolution hg)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) ?_
  intro n
  apply LSeries.norm_term_le
  rw [hcoeff, hcard, norm_mul, Complex.norm_natCast, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  simpa only [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs] using bound n
