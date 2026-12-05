import OMAStatements.S_mo_56416

open OMA.S_mo_56416 Order

theorem OMA.solution : type_of% @OMA.S_mo_56416.main := by
  have forward (α : Type _) [DistribLattice α] : primeSeparation α := by
    intro a b hab
    have disj : Disjoint (PFilter.principal a : Set α) (Ideal.principal b : Set α) :=
      Set.disjoint_left.mpr fun _ ha hb => hab (le_trans ha hb)
    obtain ⟨J, prime, hle, hdisj⟩ := DistribLattice.prime_ideal_of_disjoint_filter_ideal disj
    exact ⟨J, prime, hle Ideal.mem_principal_self,
      Set.disjoint_left.mp hdisj (show a ∈ PFilter.principal a from le_rfl)⟩
  have reverse (α : Type _) [Lattice α] (hs : primeSeparation α) (a b c : α) :
      (a ⊔ b) ⊓ (a ⊔ c) ≤ a ⊔ (b ⊓ c) := by
    by_contra fail
    obtain ⟨J, prime, hr, hn⟩ := hs _ _ fail
    have ha : a ∈ J := J.lower le_sup_left hr
    rcases prime.mem_or_mem (J.lower le_sup_right hr) with hb | hc
    · exact hn (J.lower inf_le_left (Ideal.sup_mem ha hb))
    · exact hn (J.lower inf_le_right (Ideal.sup_mem ha hc))
  intro X F _
  constructor
  · rintro ⟨D, hd⟩
    exact ⟨D.toLattice, hd, @forward F D⟩
  · rintro ⟨L, hl, hs⟩
    exact ⟨{ L with le_sup_inf := @reverse F L hs }, hl⟩
