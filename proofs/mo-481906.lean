import OMAStatements.S_mo_481906

open OMA.S_mo_481906

theorem OMA.solution : type_of% @OMA.S_mo_481906.main := by
  intro K _ n m a r A
  classical
  have same (z : ℕ) (s : Finset (Fin n ⊕ Fin z)) :
      rowRank (pad A z) s = rowRank A s.toLeft := by
    unfold rowRank
    apply congrArg (fun P : Submodule K (Fin m → K) => Module.finrank K P)
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      cases i with
      | inl i => exact Submodule.subset_span ⟨i, Finset.mem_toLeft.mpr hi, rfl⟩
      | inr i => exact Submodule.zero_mem _
    · apply Submodule.span_mono
      rintro _ ⟨i, hi, rfl⟩
      exact ⟨Sum.inl i, Finset.mem_toLeft.mp hi, rfl⟩
  have reduce (z t : ℕ) : attainable A a t ↔ attainable (pad A z) (a+z) t := by
    constructor
    · rintro ⟨s, hs, hr⟩
      refine ⟨s.disjSum Finset.univ, by simp [hs], ?_⟩
      simpa [same] using hr
    · rintro ⟨s, hs, hr⟩
      have hcard := Finset.card_toLeft_add_card_toRight (u := s)
      have hrgt : s.toRight.card ≤ z := by simpa using s.toRight.card_le_univ
      obtain ⟨v, hv, hc⟩ := Finset.exists_subset_card_eq (s := s.toLeft) (n := a) (by omega)
      refine ⟨v, hc, ?_⟩
      rw [same] at hr
      exact le_trans (Submodule.finrank_mono (Submodule.span_mono (Set.image_mono hv))) hr
  refine ⟨fun z => reduce z r, ?_⟩
  intro h z b N
  have hb : 4 ≤ b := by dsimp [b,z]; omega
  have he : N = 2*b + 2 := by dsimp [N,b,z]; omega
  refine ⟨by nlinarith [Nat.mul_self_le_mul_self hb], by omega, ?_⟩
  by_cases ha : a = 0
  · simp [ha]
  · simpa only [attainable, Nat.lt_iff_le_pred (by omega : 0 < a)] using reduce z (a-1)
