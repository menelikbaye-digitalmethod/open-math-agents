import OMAStatements.S_mo_140084

open OMA.S_mo_140084

private lemma principalFract (x : ℝ) : F x = (Int.fract (α := ℝ) x : ℂ) := by
  let z : ℂ := ((Real.pi : ℂ) - 2 * Real.pi * (Int.fract (α := ℝ) x : ℂ)) * Complex.I
  have hz : z.im = Real.pi - 2 * Real.pi * Int.fract x := by
    simp [z]
  have hlo : -Real.pi < z.im := by
    rw [hz]
    nlinarith [mul_lt_mul_of_pos_left (Int.fract_lt_one x) Real.pi_pos]
  have hhi : z.im ≤ Real.pi := by
    rw [hz]
    nlinarith [mul_nonneg Real.pi_pos.le (Int.fract_nonneg x)]
  have hexp : Complex.exp z = -Complex.exp (-2 * Complex.I * Real.pi * x) := by
    have heq : z = (Real.pi : ℂ) * Complex.I +
        ((-2 * Complex.I * Real.pi * x) + (⌊x⌋ : ℂ) * (2 * Real.pi * Complex.I)) := by
      simp only [z, Int.fract, Complex.ofReal_sub, Complex.ofReal_intCast]
      ring
    rw [heq, Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I,
      Complex.exp_int_mul_two_pi_mul_I, mul_one, neg_one_mul]
  rw [F, ← hexp, Complex.log_exp hlo hhi]
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hIz : Complex.I * z = -((Real.pi : ℂ) - 2 * Real.pi * (Int.fract (α := ℝ) x : ℂ)) := by
    dsimp only [z]
    linear_combination ((Real.pi : ℂ) - 2 * Real.pi * (Int.fract (α := ℝ) x : ℂ)) * Complex.I_mul_I
  rw [hIz]
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_140084.main := by
  intro a b f
  simp only [principalFract]
