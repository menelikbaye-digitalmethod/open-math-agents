import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R2_H2_R1

-- Credit: @Oceanswave
/-! Proves `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1.R2.H2.R1.H1`: splits any
`r : ℚ` as `q + ⌊r⌋` with `q ∈ [0, 1)` in lowest terms `a / c`, absorbs the integer shift into
`Complex.exp_int_mul_two_pi_mul_I`, bounds `y ^ N ≤ y ^ p` for `N ≥ p` on `(0, 1)`, and lifts
the explicit bound via `Ioo_mem_nhdsGT`. -/

open Complex Filter Asymptotics Topology

private lemma exp_shift_real (n : ℕ) (x : ℝ) (k : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * n * (((x + (k : ℝ) : ℝ) : ℂ))) =
    Complex.exp (2 * Real.pi * Complex.I * n * (x : ℂ)) := by
  have harg :
      2 * Real.pi * Complex.I * n * (((x + (k : ℝ) : ℝ) : ℂ)) =
      2 * Real.pi * Complex.I * n * (x : ℂ) +
      (((n : ℤ) * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R2_H2_R1.H1 := by
  intro h2 E hE r p
  let k : ℤ := ⌊r⌋
  let q : ℚ := r - (k : ℚ)
  have hq0 : 0 ≤ q := sub_nonneg.mpr (Int.floor_le r)
  have hq1 : q < 1 := by
    have hlt : r < (k : ℚ) + 1 := Int.lt_floor_add_one r
    linarith
  let a : ℕ := q.num.toNat
  let c : ℕ := q.den
  have hc_pos : 0 < c := q.pos
  have hnum_nn : 0 ≤ q.num := Rat.num_nonneg.mpr hq0
  have ha_cast : (a : ℤ) = q.num := Int.toNat_of_nonneg hnum_nn
  have ha_abs : a = q.num.natAbs := by
    have : (a : ℤ) = (q.num.natAbs : ℤ) := ha_cast.trans (Int.natAbs_of_nonneg hnum_nn).symm
    exact_mod_cast this
  have hcop : Nat.Coprime a c := by
    rw [ha_abs]
    exact q.reduced
  have ha_lt : a < c := by
    have h1 : (q.num : ℚ) / (q.den : ℚ) < 1 := by
      rwa [Rat.num_div_den]
    have hden_pos : (0 : ℚ) < (q.den : ℚ) := Nat.cast_pos.mpr hc_pos
    have h2' : (q.num : ℚ) < (q.den : ℚ) := (div_lt_one hden_pos).mp h1
    have h3 : q.num < (c : ℤ) := by exact_mod_cast h2'
    omega
  have hq_real : (q : ℝ) = (a : ℝ) / (c : ℝ) := by
    rw [Rat.cast_def, ← ha_cast]
    push_cast
    rfl
  have hr_real : (r : ℝ) = (a : ℝ) / (c : ℝ) + (k : ℝ) := by
    have hrq : r = q + (k : ℚ) := by simp [q]
    rw [hrq, Rat.cast_add, Rat.cast_intCast, hq_real]
  obtain ⟨N, hN⟩ := exists_nat_ge p
  obtain ⟨C, hC0, hC⟩ := h2 E a c hc_pos ha_lt hcop N
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun y hy => ?_⟩
  have hker :
      OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1.additiveKernel_ex.choose
        (fun n : ℕ ↦ (E.LFunction n : ℂ)) (r : ℝ) y =
      ∑' n : ℕ, (E.LFunction n : ℂ) *
        (Complex.exp (2 * Real.pi * Complex.I * n * (((a : ℝ) / (c : ℝ) : ℝ) : ℂ)) *
          (Real.exp (-(2 * Real.pi * n * y)) : ℂ)) := by
    rw [OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1.additiveKernel_ex.choose_spec,
      hr_real]
    refine tsum_congr fun n => ?_
    rw [exp_shift_real]
  rw [hker, Real.norm_of_nonneg (Real.rpow_nonneg hy.1.le p)]
  have hpow_le : y ^ N ≤ y ^ p := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hy.1 hy.2.le hN
  exact (hC y hy.1 hy.2).trans (mul_le_mul_of_nonneg_left hpow_le hC0)
