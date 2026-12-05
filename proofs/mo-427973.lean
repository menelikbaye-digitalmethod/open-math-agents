import OMAStatements.S_mo_427973

theorem OMA.solution : type_of% @OMA.S_mo_427973.main := by
  refine ⟨fun q l hq => ?_, fun q l => by ring⟩
  have bound := sq_le_sq₀ (abs_nonneg (l-q-1)) (show 0 ≤ 2*Real.sqrt q by positivity)
  rw [sq_abs,abs_le,mul_pow,Real.sq_sqrt hq] at bound
  constructor
  · rintro ⟨lo, hi⟩
    have := bound.mpr ⟨by linarith, by linarith⟩
    nlinarith
  · intro h
    obtain ⟨lo, hi⟩ := bound.mp (by nlinarith)
    constructor <;> linarith
