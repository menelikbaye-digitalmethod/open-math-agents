import OMAStatements.S_mo_407298
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_407298.main := by
  intro X _ _ _ Smooth lap hs hcont hconst hmax hmin t c ht hc
  have hc2 : 0 < c ^ 2 := by positivity
  have hr : 0 < 4 * t / c ^ 2 := by positivity
  have hscale : Real.exp (Real.log (4 * t / c ^ 2)) * c ^ 2 = 4 * t := by
    rw [Real.exp_log hr, div_mul_cancel₀ _ hc2.ne']
  constructor
  · refine ⟨fun _ => Real.log (4 * t / c ^ 2), hs _, fun x => ?_⟩
    rw [hconst, hscale]
    push_cast
    ring
  · intro u hu heq x
    have scalar (z : X) : lap u z = 4 * t - Real.exp (u z) * c ^ 2 := by
      have e := congrArg Complex.im (heq z)
      simp only [Complex.mul_im, Complex.div_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_re,
        Complex.exp_ofReal_im, mul_zero, sub_zero, zero_mul, one_mul,
        inv_zero, zero_div] at e
      norm_num at e ⊢
      linarith
    obtain ⟨a, _, ha⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty (hcont u hu).continuousOn
    obtain ⟨b, _, hb⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty (hcont u hu).continuousOn
    have ha' : ∀ y, u y ≤ u a := fun y => ha (Set.mem_univ y)
    have hb' : ∀ y, u b ≤ u y := fun y => hb (Set.mem_univ y)
    have hA := hmax u hu a ha'
    have hB := hmin u hu b hb'
    rw [scalar] at hA hB
    have h₁ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (ha' x)) hc2.le
    have h₂ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hb' x)) hc2.le
    have h : Real.exp (u x) * c ^ 2 = 4 * t := by linarith
    constructor
    · rw [h, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num
    · exact Real.exp_injective (mul_right_cancel₀ hc2.ne' (h.trans hscale.symm))
