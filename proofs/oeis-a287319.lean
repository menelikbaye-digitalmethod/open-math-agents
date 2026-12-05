import OMAStatements.S_oeis_a287319

open OMA.S_oeis_a287319

set_option maxHeartbeats 1600000 in
private theorem fifth : IsLeast {k : ℕ | 0 < k ∧ reduced 5 k}
    318400215865581346424671 := by
  constructor
  · exact ⟨by decide, 477600323798372019637007, rfl, 716400485697558029455511, rfl,
      1074600728546337044183267, rfl, 1611901092819505566274901, rfl,
      2417851639229258349412352, rfl, 81, by decide⟩
  · intro k hk
    obtain ⟨_, a, ha, b, hb, c, hc, d, hd, f, hf, e, he⟩ := hk
    have hlinear : 243*(k+1) = 32*(2^e+1) := by
      linarith only [ha, hb, hc, hd, hf, he]
    clear ha hb hc hd hf he
    have hbound : 81 ≤ e := by
      by_contra! h
      have table : ∀ i : Fin 81, ¬ 243 ∣ 32*(2^(i : ℕ)+1) := by decide +kernel
      exact table ⟨e,h⟩ ⟨k+1, hlinear.symm⟩
    have hp : (2 : ℕ)^81 ≤ 2^e := Nat.pow_le_pow_right (by decide) hbound
    norm_num at hp
    omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a287319.main) := by
  intro h
  obtain ⟨e, hit, hmin⟩ := (h 5 _ (by decide) fifth).2
  obtain ⟨_, t, ht⟩ := hit
  have hpre : hail^[5] 283022414102738974599707 = 318400215865581346424671 := by decide
  have hk := hmin (show 283022414102738974599707 ∈ starts e from
    ⟨by decide, t+5, by rw [Function.iterate_add_apply, hpre, ht]⟩)
  omega
