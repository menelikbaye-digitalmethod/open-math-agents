import OMAStatements.S_mo_303772

open OMA.S_mo_303772

theorem OMA.solution : type_of% @OMA.S_mo_303772.main := by
  constructor
  · intro S hS
    let m := ∏ p ∈ S, p
    have hm : 0 < m := Finset.prod_pos fun p hp => (hS p hp).pos
    refine ⟨m, hm, ?_, ?_⟩
    · intro p hp i
      simp [(ZMod.natCast_eq_zero_iff m p).2 (Finset.dvd_prod_of_mem id hp)]
    · intro y
      have hq : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
      simp [hq]
  · intro t
    simp
