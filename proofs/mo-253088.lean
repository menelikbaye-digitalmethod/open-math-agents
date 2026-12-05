import OMAStatements.S_mo_253088

-- Credit: @grp06

open OMA.S_mo_253088
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_253088.main := by
  classical
  refine ⟨fun n w a hw htot _ => ?_, ?_⟩
  · have hm (ω : Fin n × Bool) : 0 ≤ mass w ω := div_nonneg (hw ω.1) (by norm_num)
    refine ⟨hm, by rw [← htot]; simp [Fintype.sum_prod_type, mass]; exact Finset.sum_congr rfl fun _ _ => by ring,
      by simp [expectation, Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun _ _ => by simp [mass, opened, other]; ring,
      fun v hv hobs => ?_⟩
    let M := observationMass w a v; let S := smallerMass w a v
    have hS : 0 ≤ S := Finset.sum_nonneg fun ω _ => by split_ifs <;> [exact hm ω; exact le_rfl]
    have hSM : S ≤ M := Finset.sum_le_sum fun ω _ => by
      by_cases h : opened a ω = v ∧ ω.2 = true <;> [simp [h]; (rw [if_neg h]; split_ifs <;> [exact hm ω; exact le_rfl])]
    have hT : (∑ ω, if opened a ω = v then mass w ω * other a ω else 0) = v * (3 * S + M) / 2 := by
      have hc : ∀ ω : Fin n × Bool, (if opened a ω = v then mass w ω * other a ω else 0) =
          v * (3 * (if opened a ω = v ∧ ω.2 = true then mass w ω else 0) +
            if opened a ω = v then mass w ω else 0) / 2 := fun ⟨i, b⟩ => by
        by_cases h : opened a (i, b) = v
        · cases b
          · have hi : 2 * a i = v := by simpa [opened] using h
            have ho : other a (i, false) = v / 2 := by simp [other]; linarith
            simp [h, ho]; ring
          · have hi : a i = v := by simpa [opened] using h
            simp [h, other, hi]; ring
        · simp [h]
      simp_rw [hc]; simp only [S, M, smallerMass, observationMass, div_eq_mul_inv,
        Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    have hG : conditionalOther w a v - v = v * (3 * posterior w a v - 1) / 2 := by
      have hM0 : M ≠ 0 := hobs.ne'
      change _ / M - v = v * (3 * (S / M) - 1) / 2; rw [hT]; field_simp; ring
    exact ⟨⟨div_nonneg hS hobs.le, (div_le_one hobs).2 hSM⟩, hG,
      by rw [← sub_pos, hG, div_pos_iff_of_pos_right two_pos, mul_pos_iff_of_pos_left hv]; constructor <;> intro h <;> linarith⟩
  · dsimp only; repeat' apply And.intro
    all_goals norm_num [observationMass, smallerMass, posterior, conditionalOther, mass, opened, other,
      Fintype.sum_prod_type, Fintype.sum_bool, Fintype.univ_unit, Finset.sum_singleton]
