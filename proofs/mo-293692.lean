import OMAStatements.S_mo_293692
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_293692.main := by
  intro G _ g
  constructor
  · rintro ⟨_, h⟩ k hk
    exact ⟨_, Subgroup.normalClosure_normal, h k hk⟩
  · intro h
    have hdvd : ∀ (N : Subgroup G) [N.Normal],
        orderOf (QuotientGroup.mk g : G ⧸ N) ∣ orderOf g := by
      intro N _
      exact orderOf_map_dvd (QuotientGroup.mk' N) g
    refine ⟨?_, ?_⟩
    · by_contra hne
      have hpos : 0 < orderOf g := Nat.pos_of_ne_zero hne
      obtain ⟨N, hN, hord⟩ := h (orderOf g + 1) (by omega)
      have := hdvd N
      rw [hord] at this
      have := Nat.le_of_dvd hpos this
      omega
    · intro k hk
      obtain ⟨N, hN, hord⟩ := h k hk
      set M := Subgroup.normalClosure ({g ^ k} : Set G) with hM
      have hgkN : g ^ k ∈ N := by
        have := pow_orderOf_eq_one (QuotientGroup.mk g : G ⧸ N)
        rw [hord, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at this
        exact this
      have hMN : M ≤ N := Subgroup.normalClosure_le_normal (by simpa using hgkN)
      have hgkM : g ^ k ∈ M := Subgroup.subset_normalClosure (Set.mem_singleton _)
      apply Nat.dvd_antisymm
      · apply orderOf_dvd_of_pow_eq_one
        rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
        exact hgkM
      · have e := orderOf_map_dvd (QuotientGroup.map M N (MonoidHom.id G) hMN)
          (QuotientGroup.mk g : G ⧸ M)
        have e2 : (QuotientGroup.map M N (MonoidHom.id G) hMN) (QuotientGroup.mk g : G ⧸ M)
            = (QuotientGroup.mk g : G ⧸ N) := rfl
        rw [e2, hord] at e
        exact e
