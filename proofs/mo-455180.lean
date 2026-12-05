import OMAStatements.S_mo_455180

theorem OMA.solution : type_of% @OMA.S_mo_455180.main := by
  intro p hp
  constructor
  · rintro ⟨q, hq, h⟩
    by_contra hne
    have htwo : (2 : ZMod p) ≠ 0 := by
      intro hz
      have hd := (ZMod.natCast_eq_zero_iff 2 p).mp hz
      have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
      have := hp.out.two_le
      omega
    have hinj := (Finite.injective_iff_surjective (f := q)).mpr hq
    obtain ⟨a, ha⟩ := hq 1
    obtain ⟨b, hb⟩ := hq (-1)
    have he : q (2 * a) = q (2 * b) := by rw [← h a, ← h b, ha, hb]; ring
    have hab : a = b := mul_left_cancel₀ htwo (hinj he)
    have hone : (1 : ZMod p) = -1 := ha.symm.trans (hab ▸ hb)
    apply htwo
    linear_combination hone
  · rintro rfl
    refine ⟨fun t => t + 1, ?_, ?_⟩
    · intro y
      exact ⟨y - 1, sub_add_cancel _ _⟩
    · intro t
      have h2 : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
      rw [h2]
      norm_num
      linear_combination -h2
