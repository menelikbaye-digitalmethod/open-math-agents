import OMAStatements.S_mo_453534

open OMA.S_mo_453534

private def dg (n : ℤ) : ℕ := if n.natAbs = 2 then 3 else n.natAbs

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_453534.main) := by
  intro h
  have hpos (a b : ℤ) (hb : 0 < b) : ∃ q r, a = b * q + r ∧ (r = 0 ∨ dg r < dg b) := by
    have hm0 := Int.emod_nonneg a hb.ne'; have hm1 := Int.emod_lt_of_pos a hb; have hd := Int.mul_ediv_add_emod a b
    by_cases hc : 2 * (a % b) ≤ b
    · exact ⟨a / b, a % b, hd.symm, .inr (by unfold dg; split_ifs <;> omega)⟩
    · exact ⟨a / b + 1, a % b - b, by linarith, .inr (by unfold dg; split_ifs <;> omega)⟩
  have hE : IsEuclideanDegree dg := ⟨fun a b hb => by
      rcases lt_or_gt_of_ne hb with hn | hp
      · obtain ⟨q, r, he, hr⟩ := hpos a (-b) (neg_pos.2 hn)
        exact ⟨-q, r, by linarith, by simpa [dg] using hr⟩
      · exact hpos a b hp,
    fun a b ha hb => by
      have hab := Int.natAbs_mul a b; have hb1 := Int.natAbs_pos.2 hb
      have hle : a.natAbs ≤ (a * b).natAbs := hab ▸ Nat.le_mul_of_pos_right _ hb1
      unfold dg; split_ifs <;> omega⟩
  obtain ⟨q, r, h1, h2, h3⟩ := h ℤ dg hE 5 3 (by decide)
  have hr : r = -1 := by unfold dg at h2; rcases h2 with rfl | h2 <;> [omega; (split_ifs at h2 <;> omega)]
  subst hr; unfold dg at h3; revert h3; decide
