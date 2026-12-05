import OMAStatements.S_mo_218905

open OMA.S_mo_218905

theorem OMA.solution : type_of% @OMA.S_mo_218905.main := by
  intro k _ _ E _ hj hs
  obtain ⟨D, hD, hred, hv⟩ := hs 1
  let ρ := (TrivSqZeroExt.fstHom k k k).toRingHom
  have h4 : D.c₄.fst = E.c₄ := by
    change ρ D.c₄ = E.c₄
    rw [← D.map_c₄ ρ, hred]
  have h6 : D.c₆.fst = E.c₆ := by
    change ρ D.c₆ = E.c₆
    rw [← D.map_c₆ ρ, hred]
  have squareZero (z : DualNumber k) (h : z.fst = 0) : z^2 = 0 := by
    apply TrivSqZeroExt.ext <;> simp [pow_two, h, DualNumber.snd_mul]
  have jDelta {A : Type} [CommRing A] (W : WeierstrassCurve A) [W.IsElliptic] :
      W.Δ * W.j = W.c₄^3 := by
    rw [WeierstrassCurve.j, ← mul_assoc, ← W.coe_Δ']
    rw [Units.mul_inv, one_mul]
  cases hj with
  | inl hz =>
    have hz4 := squareZero D.c₄ (h4.trans (E.j_eq_zero_iff.mp hz))
    have hd : D.j = 0 := D.j_eq_zero_iff'.mpr (by rw [pow_succ D.c₄ 2, hz4, zero_mul])
    rw [hd] at hv
    exact zero_ne_one hv
  | inr h1728 =>
    have he : E.c₆ ^ 2 = 0 := by
      linear_combination E.c_relation - (jDelta E) + E.Δ * h1728
    have hz6 := squareZero D.c₆ (h6.trans ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp he))
    have hprod : D.Δ * D.j = D.Δ * 1728 := by
      linear_combination jDelta D - D.c_relation + hz6
    have hd : D.j = 1728 := D.isUnit_Δ.mul_left_cancel hprod
    rw [hd] at hv
    exact zero_ne_one (show (0 : k) = 1 from hv)
