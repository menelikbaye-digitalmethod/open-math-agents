import OMAStatements.S_mo_304316
open OMA.S_mo_304316 Finset
theorem OMA.solution : type_of% @OMA.S_mo_304316.main := by
  classical
  constructor
  · intro r n a x
    apply sum_congr rfl
    intro u _
    have hs : bad u = ∅ ↔ ∀ i : Fin r, u i.castSucc < u i.succ := by
      simp [bad, Finset.filter_eq_empty_iff]
    rw [← sum_mul, sum_powerset_neg_one_pow_card]
    by_cases h : bad u = ∅
    · simp [h, hs.mp h]
    · have hnot : ¬ ∀ i : Fin r, u i.castSucc < u i.succ := fun q => h (hs.mpr q)
      rw [if_neg hnot, if_neg h, zero_mul]
  · intro R _ a b c d e f
    rw [Matrix.det_fin_three]
    simp
    ring
