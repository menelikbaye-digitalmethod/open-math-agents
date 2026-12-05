import OMAStatements.S_mo_26719

-- Problem: unit triangles with vertices on circles (MathOverflow 26719)
-- Credit: @yhay81
-- The degenerate example from the comments: c₁ = circle of center 3 and radius 3 (through 0),
-- c₂ = c₃ = unit circle centred at 0. For every point q of the unit circle, the triangle
-- (0, q, ω q) with ω = 1/2 + (√3/2) i is a unit equilateral triangle.

namespace OMA.P26719

open Complex

noncomputable def ω : ℂ := (1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * I

noncomputable def q (t : ℝ) : ℂ := (t : ℂ) + ((Real.sqrt (1 - t ^ 2) : ℝ) : ℂ) * I

lemma sq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

lemma norm_ω : ‖ω‖ = 1 := by
  rw [norm_eq_sqrt_sq_add_sq]
  simp only [ω, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
  norm_num
  nlinarith [sq3]

lemma norm_one_sub_ω : ‖1 - ω‖ = 1 := by
  rw [norm_eq_sqrt_sq_add_sq]
  simp only [ω, sub_re, sub_im, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re,
    I_im, one_re, one_im]
  norm_num
  nlinarith [sq3]

lemma norm_q {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) : ‖q t‖ = 1 := by
  have h1 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  rw [norm_eq_sqrt_sq_add_sq]
  simp only [q, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
  simp [Real.sq_sqrt h1]

lemma q_re (t : ℝ) : (q t).re = t := by
  simp [q]

end OMA.P26719

open OMA.P26719 in
theorem OMA.solution : type_of% @OMA.S_mo_26719.main := by
  refine ⟨![3, 0, 0], ![3, 1, 1], ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num
  · norm_num
  · norm_num
  · refine Set.infinite_of_injOn_mapsTo (s := Set.Icc (-1 : ℝ) 1)
      (f := fun t => ![0, q t, ω * q t]) ?_ ?_ (Set.Icc_infinite (by norm_num))
    · intro t _ s _ h
      have h1 : q t = q s := congrFun h 1
      have := congrArg Complex.re h1
      rwa [q_re, q_re] at this
    · intro t ht
      have hq := norm_q ht
      simp only [Set.mem_setOf_eq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i
        fin_cases i
        · simp [dist_eq_norm]
        · simp [dist_eq_norm, hq]
        · simp [dist_eq_norm, norm_mul, norm_ω, hq]
      · simp [dist_eq_norm, hq]
      · show dist (q t) (ω * q t) = 1
        rw [dist_eq_norm, show q t - ω * q t = (1 - ω) * q t by ring, norm_mul, norm_one_sub_ω, hq, one_mul]
      · simp [dist_eq_norm, norm_mul, norm_ω, hq]
