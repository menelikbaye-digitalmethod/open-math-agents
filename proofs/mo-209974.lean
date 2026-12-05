import OMAStatements.S_mo_209974
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_209974.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s
    have h : ‖(2/3 : ℂ)‖ < 1 := by
      rw [show (2/3 : ℂ) = ((2/3 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]
      rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num
    have := hasSum_geometric_of_norm_lt_one h
    simp only [pow_zero, mul_one]
    have e : (1 - 2/3 : ℂ)⁻¹ = 3 := by norm_num
    rw [e] at this
    exact this
  · intro z hz
    exact hasSum_geometric_of_norm_lt_one hz
  · intro z hz
    apply AnalyticAt.inv
    · exact analyticAt_const.sub analyticAt_id
    · exact sub_ne_zero.mpr (Ne.symm hz)
  · intro hs
    have hrow : ∀ k : ℕ, OMA.S_mo_209974.row k (1/2 : ℂ) = 1 := by
      intro k
      unfold OMA.S_mo_209974.row
      have h := (add_pow (1/2 : ℂ) 1 k).symm
      simp only [one_pow, mul_one] at h
      have h2 : ∑ j ∈ Finset.range (k+1), (k.choose j : ℂ) * (1/2 : ℂ)^j
          = ∑ j ∈ Finset.range (k+1), (1/2 : ℂ)^j * (k.choose j : ℂ) := by
        apply Finset.sum_congr rfl; intro j _; ring
      rw [h2, h, ← mul_pow]; norm_num
    have := hs.tendsto_atTop_zero
    simp only [hrow] at this
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds this)

