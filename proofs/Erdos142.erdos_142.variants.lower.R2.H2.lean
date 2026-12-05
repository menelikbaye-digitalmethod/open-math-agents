import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2.H2 := by
  intro k t B hB f ⟨a, d, hd, h⟩
  have E {x y} : 4 ^ x < 4 ^ y * 4 ∧ 4 ^ y < 4 ^ x * 4 → x = y := by
    simp [← pow_succ, pow_lt_pow_iff_right₀]
    omega
  have M {j c} h := Finset.mem_Icc.1 (@hB j c h)
  have ⟨p, _, u, _⟩ := h 1 (by omega)
  have ⟨q, _, v, _⟩ := h 2 t
  have := M u; have := M v
  obtain rfl := @E p q (by omega)
  have ⟨J, c, _, _⟩ := h 0 (by omega)
  refine f J ⟨c, d, hd, fun i t => ?_⟩
  induction i
  simpa
  have ⟨q, e, u, _⟩ := h _ t
  have := M u; have := M (‹_ → _› (by omega)); ring_nf at *
  obtain rfl := @E q J (by omega)
  convert u
  omega
