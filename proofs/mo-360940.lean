import OMAStatements.S_mo_360940
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_360940.main := by
  refine ⟨fun x => x / 2, fun x => x * 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · fun_prop
  · fun_prop
  · intro x hx; change 0 ≤ x at hx; change 0 ≤ x / 2; positivity
  · intro x hx; change 0 ≤ x at hx; change 0 ≤ x * 2; positivity
  · intro x _; dsimp; ring
  · intro x _; dsimp; ring
  · norm_num
  · norm_num [HasDerivAt.deriv ((hasDerivAt_id (0 : ℝ)).div_const 2)]
  · rintro ⟨r, γ, hr, _, _, hmaps, hzero, hderiv, _⟩
    have hmin : IsLocalMin γ 0 := by
      apply Filter.Eventually.mono (Icc_mem_nhds (show -r < (0 : ℝ) by linarith) hr)
      intro t ht
      rw [hzero]
      exact hmaps ht
    exact hderiv hmin.deriv_eq_zero
