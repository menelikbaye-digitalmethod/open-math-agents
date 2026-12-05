import OMAStatements.S_mo_384720

open OMA.S_mo_384720
private theorem shifted (n : ℕ) (B : E n →L[ℝ] E n) (c : ℝ) (hc : 0 ≤ c)
    (v : E n) (hv : ‖v‖=1) : c-‖B‖ ≤ ‖c • v + B v‖ := by
  have h := norm_add_le (c • v + B v) (-B v)
  have h' := B.le_opNorm v
  simp [norm_smul,Real.norm_eq_abs,abs_of_nonneg hc,hv] at h h'
  linarith
theorem OMA.solution : type_of% @OMA.S_mo_384720.main := by
  refine ⟨shifted, ?_, ?_⟩
  · intro n hn
    have h : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hp : (0:ℝ) < n := by positivity
    field_simp
    nlinarith [mul_nonneg (show 0 ≤ (n:ℝ)^5 by positivity) (sub_nonneg.mpr h)]
  · intro n B c hc hB v hv
    linarith [shifted n B c hc v hv]
