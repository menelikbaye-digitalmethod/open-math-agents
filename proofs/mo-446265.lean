import OMAStatements.S_mo_446265

theorem OMA.solution : type_of% @OMA.S_mo_446265.main := by
  refine ⟨fun G _ h => ?_, fun G _ h => ?_⟩
  · obtain ⟨g, k, hg, hk, hgk⟩ := h 1 1 2 one_pos one_pos two_pos
    rw [orderOf_eq_one_iff] at hg hk
    subst hg; subst hk
    simp at hgk
  · have hnc : ∃ a b : G, a * b ≠ b * a := by
      by_contra hc
      simp only [not_exists, not_not] at hc
      obtain ⟨g, k, hg, hk, hgk⟩ := h 2 2 3 (by norm_num) (by norm_num) (by norm_num)
      have hg2 : g ^ 2 = 1 := by rw [← hg]; exact pow_orderOf_eq_one g
      have hk2 : k ^ 2 = 1 := by rw [← hk]; exact pow_orderOf_eq_one k
      have h2 : (g * k) ^ 2 = 1 := by
        rw [(show Commute g k from hc g k).mul_pow, hg2, hk2, one_mul]
      have := orderOf_dvd_of_pow_eq_one h2
      rw [hgk] at this
      norm_num at this
    refine ⟨?_, ?_, hnc⟩
    · by_contra hfin
      rw [not_infinite_iff_finite] at hfin
      have hc1 : 1 ≤ Nat.card G := Nat.card_pos
      obtain ⟨g, k, hg, -, -⟩ := h (Nat.card G + 1) 2 2 (by omega) (by norm_num) (by norm_num)
      have := orderOf_le_card (x := g)
      omega
    · intro hcyc
      obtain ⟨a, b, hab⟩ := hnc
      exact hab (IsCyclic.commGroup.mul_comm a b)
