import OMAStatements.S_mo_478454

theorem OMA.solution : type_of% @OMA.S_mo_478454.main := by
  intro p q _ hp hpq _ _ hleg i hi a0 a1 a2 a3 _ _ _ _ _ hsum
  have hq : q.Prime := Fact.out
  have hsum' := congrArg (fun x : ℤ => (x : ZMod q)) hsum
  push_cast at hsum'
  have hpz : ((p : ℤ) : ZMod q) ≠ 0 := by
    rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm
  obtain ⟨x, hx⟩ := (legendreSym.eq_one_iff q hpz).mp hleg
  rw [Int.cast_natCast] at hx hpz
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hpz (by simpa using hx)
  refine ⟨x⁻¹, inv_ne_zero hx0, ?_⟩
  rw [Matrix.det_smul, Matrix.det_fin_two_of, Fintype.card_fin]
  have hdet : ((a0 : ZMod q) + i * a1) * (a0 - i * a1) - (a2 + i * a3) * (-a2 + i * a3)
      = x * x := by
    rw [← hx]
    linear_combination hsum' - ((a1 : ZMod q) ^ 2 + (a3 : ZMod q) ^ 2) * hi
  rw [hdet]
  field_simp
