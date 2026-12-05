import OMAStatements.S_mo_206987

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_206987.main := by
  intro Ω _ μ _ θ θhat score herr hprod hid K hK hb
  apply (div_le_iff₀ hK).2
  rw [← hid, ← integral_mul_const]
  apply integral_mono_ae hprod (herr.abs.mul_const K)
  filter_upwards [hb] with ω hω
  exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hω (abs_nonneg _))
