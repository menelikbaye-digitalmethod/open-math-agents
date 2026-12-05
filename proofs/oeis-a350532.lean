import OMAStatements.S_oeis_a350532

open OMA.S_oeis_a350532 Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a350532.main) := fun H => by
  have h : T 0 1 = 1 := by
    rw [T, Set.ncard_eq_one]
    refine ⟨1, ?_⟩
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hp,hd,-⟩
      have e := eq_C_of_natDegree_le_zero (p := p) hd.le
      rw [e] at hp ⊢
      have hc : p.coeff 0 ≠ 0 := fun h => hp (by rw [h, map_zero])
      have h1 : p.coeff 0 = (1 : ZMod 2) := Fin.eq_one_of_ne_zero _ hc
      simp only [h1, map_one]
    · rintro rfl
      refine ⟨by simp, by simp, by rw [← C_1, support_C one_ne_zero]; simp, 1, 2, by decide, by simp⟩
  exact (by decide : ¬ Nat.Prime 0) ((H.1 0).1 h).1
