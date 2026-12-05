import OMAStatements.S_mo_27015

open OMA.S_mo_27015
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_27015.main := by
  intro B A R T basePrice addonPrice baseQuota addonQuota usage mask price hu hp budget
  have hmin (base : Fin B → ℤ) (addon : Fin A → ℤ) (hchoice : choices base addon) :
      let quota := allowance baseQuota addonQuota base addon
      let fixed := fixedCharge basePrice addonPrice base addon
      let actual := bill fixed price (directExcess usage mask addon quota)
      (∃ covered excess, feasible usage mask addon quota covered excess ∧
          bill fixed price excess = actual) ∧
      (∀ covered excess, feasible usage mask addon quota covered excess →
          actual ≤ bill fixed price excess) := by
    dsimp only
    let covered : Fin R → Fin T → ℤ := fun r t =>
      if 0 < freeCount mask addon r t then usage r t else 0
    have hcount (r : Fin R) (t : Fin T) : 0 ≤ freeCount mask addon r t := by
      unfold freeCount
      exact Finset.sum_nonneg fun a _ => by
        split_ifs
        · exact (hchoice.2.2 a).1
        · exact le_rfl
    have hsplit (r : Fin R) :
        (∑ t, usage r t) =
          (∑ t, covered r t) + ∑ t, if 0 < freeCount mask addon r t then 0 else usage r t := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro t _
      dsimp [covered]
      split_ifs <;> simp
    constructor
    · refine ⟨covered, directExcess usage mask addon _, ⟨?_, ?_⟩, rfl⟩
      · intro r t
        dsimp [covered]
        split_ifs with h
        · exact ⟨hu r t, le_rfl, le_mul_of_one_le_right (hu r t) (by omega)⟩
        · exact ⟨le_rfl, hu r t, mul_nonneg (hu r t) (hcount r t)⟩
      · intro r
        unfold directExcess
        constructor
        · exact le_max_left _ _
        · rw [hsplit r]
          have h := le_max_right (0 : ℤ)
            ((∑ t, if 0 < freeCount mask addon r t then 0 else usage r t) -
              allowance baseQuota addonQuota base addon r)
          linarith
    · intro c e hf
      unfold bill
      apply add_le_add_right
      apply Finset.sum_le_sum
      intro r _
      apply mul_le_mul_of_nonneg_left _ (hp r)
      unfold directExcess
      apply max_le (hf.2 r).1
      have hc : (∑ t, c r t) ≤ ∑ t, covered r t := by
        apply Finset.sum_le_sum
        intro t _
        dsimp [covered]
        split_ifs with h
        · exact (hf.1 r t).2.1
        · have hz : freeCount mask addon r t = 0 := by
            have := hcount r t
            omega
          simpa [hz] using (hf.1 r t).2.2
      have he := (hf.2 r).2
      rw [hsplit r] at he
      linarith
  constructor
  · rintro ⟨base, addon, hchoice, hbudget⟩
    obtain ⟨covered, excess, hf, hbill⟩ := (hmin base addon hchoice).1
    exact ⟨base, addon, covered, excess, hchoice, hf, hbill.le.trans hbudget⟩
  · rintro ⟨base, addon, covered, excess, hchoice, hf, hbudget⟩
    exact ⟨base, addon, hchoice, ((hmin base addon hchoice).2 covered excess hf).trans hbudget⟩
