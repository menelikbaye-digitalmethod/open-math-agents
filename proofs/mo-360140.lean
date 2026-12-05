import OMAStatements.S_mo_360140
-- Credit: @RGerhardt-Pressmind
open OMA.S_mo_360140
theorem OMA.solution : type_of% @OMA.S_mo_360140.main := by
  refine ⟨?_,?_,?_⟩
  · intro d ω D V ho hv
    unfold ratio deficit
    rw [div_pow]
    field_simp <;> ring
  · intro d D V s hs
    unfold ratio
    rw [mul_pow]
    by_cases hV : V=0
    · simp [hV]
    · field_simp
  · intro b c α hb hbc hcb hs
    dsimp [ratio]
    have hc : 0<c := hb.trans_le hbc
    constructor
    · apply (div_le_div_iff₀ hs (by positivity)).2
      nlinarith only [mul_nonneg (mul_nonneg hc.le hs.le) (sub_nonneg.mpr hbc)]
    · apply (div_lt_div_iff₀ (by positivity) hs).2
      nlinarith only [mul_pos (mul_pos hc hs) (sub_pos.mpr hcb)]
