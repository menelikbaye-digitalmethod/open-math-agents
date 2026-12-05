import OMAStatements.S_mo_287746

open OMA.S_mo_287746

private theorem localUnit_iff {S : Type*} [Semigroup S] (b : S) :
    StronglyRegular b ↔ LocalUnit b := by
  constructor
  · rintro ⟨x, y, hx, hy⟩
    let e := b * x
    have e_alt : e = y * b := calc
      e = (y * (b * b)) * x := by rw [← hy]
      _ = y * ((b * b) * x) := mul_assoc _ _ _
      _ = y * b := by rw [← hx]
    have be : b * e = b := by change b * (b * x) = b; rw [← mul_assoc, ← hx]
    have eb : e * b = b := by rw [e_alt, mul_assoc, ← hy]
    have ee : e * e = e := by
      change e * (b * x) = b * x
      rw [← mul_assoc, eb]
    let c := e * x
    have c_alt : c = y * e := by change e * x = y * (b * x); rw [← mul_assoc, ← e_alt]
    refine ⟨e, c, ee, eb, be, ?_, ?_, ?_, ?_⟩
    · change e * (e * x) = e * x
      rw [← mul_assoc, ee]
    · rw [c_alt, mul_assoc, ee]
    · change b * (e * x) = b * x
      rw [← mul_assoc, be]
    · rw [c_alt, mul_assoc, eb, ← e_alt]
  · rintro ⟨e, c, _, eb, be, _, _, bc, cb⟩
    refine ⟨c, c, ?_, ?_⟩
    · rw [mul_assoc, bc, be]
    · rw [← mul_assoc, cb, eb]

theorem OMA.solution : type_of% @OMA.S_mo_287746.main := by
  constructor
  · intro S _ a
    constructor
    · constructor <;> rintro ⟨b, hab, hb⟩
      · exact ⟨b, hab, (localUnit_iff b).mp hb⟩
      · exact ⟨b, hab, (localUnit_iff b).mpr hb⟩
    · rintro ⟨b, hab, hb⟩
      refine ⟨b, hab, (localUnit_iff b).mpr ?_⟩
      exact ⟨b, b, hb, hb, hb, hb, hb, hb, hb⟩
  · let a : ℚ := 2
    refine ⟨ℚ, inferInstance, a, ?_, ?_⟩
    · refine ⟨1 / 2, ?_, 2, 2, ?_, ?_⟩ <;> norm_num [a, MutualInverses]
    · rintro ⟨b, hab, hb⟩
      have h : b = 1 ∨ b = 0 := by
        have hz : b * (b - 1) = 0 := by linear_combination hb
        exact (mul_eq_zero.mp hz).elim Or.inr (fun e => Or.inl (sub_eq_zero.mp e))
      rcases h with rfl | rfl <;> norm_num [a, MutualInverses] at hab
