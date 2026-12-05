import OMAStatements.S_mo_335885

open OMA.S_mo_335885

theorem OMA.solution : type_of% @OMA.S_mo_335885.main := by
  classical
  intro R M _ _ _ hIsoartinian
  have exists_isosimple (N : Submodule R M) (hN : N ≠ ⊥) :
      ∃ L ≤ N, IsIsosimple L := by
    by_contra hNone
    let NonzeroBelow := {L : Submodule R M // L ≤ N ∧ L ≠ ⊥}
    have step (L : NonzeroBelow) :
        ∃ K : NonzeroBelow, K.val ≤ L.val ∧ ¬ Nonempty (K.val ≃ₗ[R] L.val) := by
      have hNotSimple : ¬ IsIsosimple L.val := fun h => hNone ⟨L.val, L.property.1, h⟩
      have hBad : ∃ K ≤ L.val, K ≠ ⊥ ∧ ¬ Nonempty (K ≃ₗ[R] L.val) := by
        by_contra hAll
        refine hNotSimple ⟨L.property.2, fun K hKL hK => ?_⟩
        by_contra hNotIso
        exact hAll ⟨K, hKL, hK, hNotIso⟩
      obtain ⟨K, hKL, hK, hNotIso⟩ := hBad
      exact ⟨⟨K, hKL.trans L.property.1, hK⟩, hKL, hNotIso⟩
    choose next hLe hNotIso using step
    let chain : ℕ → NonzeroBelow := Nat.rec ⟨N, le_rfl, hN⟩ (fun _ L => next L)
    obtain ⟨n, _, hStable⟩ := hIsoartinian (fun n => (chain n).val)
      (antitone_nat_of_succ_le fun n => hLe (chain n))
    obtain ⟨e⟩ := hStable (n + 1) (Nat.le_succ n)
    exact hNotIso (chain n) ⟨e.symm⟩
  let families : Set (Set (Submodule R M)) := {S | sSupIndep S ∧ ∀ L ∈ S, IsIsosimple L}
  obtain ⟨S, hS⟩ := zorn_subset families (by
    intro c hc hChain
    refine ⟨⋃₀ c, ⟨iSupIndep_sUnion_of_directed hChain.directedOn
      (fun T hT => (hc hT).1), ?_⟩, fun _ => Set.subset_sUnion_of_mem⟩
    intro L hL
    obtain ⟨T, hT, hLT⟩ := Set.mem_sUnion.mp hL
    exact (hc hT).2 L hLT)
  obtain ⟨⟨hIndep, hSimple⟩, hMax⟩ := maximal_subset_iff'.mp hS
  refine ⟨sSup S, ?_, S, hIndep, hSimple, rfl⟩
  intro N hN hBot
  obtain ⟨L, hLN, hL⟩ := exists_isosimple N hN
  have hDisjoint : Disjoint L (sSup S) := (disjoint_iff.mpr hBot).mono_left hLN
  have hNew : L ∉ S := fun hLS =>
    hL.1 (disjoint_self.mp (hDisjoint.mono_right (le_sSup hLS)))
  have hInsert : sSupIndep (insert L S) := by
    intro K hK
    rcases Set.mem_insert_iff.mp hK with rfl | hKS
    · rw [Set.insert_sdiff_self_of_notMem hNew]
      exact hDisjoint
    · have hLK : L ≠ K := fun h => hNew (h.symm ▸ hKS)
      rw [Set.insert_sdiff_of_notMem S (by simpa using hLK), sSup_insert, sup_comm]
      exact (hIndep hKS).disjoint_sup_right_of_disjoint_sup_left
        (hDisjoint.symm.mono_left (sup_le (le_sSup hKS) (sSup_le_sSup Set.sdiff_subset)))
  apply hNew
  refine hMax ⟨hInsert, ?_⟩ (Set.subset_insert L S) (Set.mem_insert L S)
  intro K hK
  rcases Set.mem_insert_iff.mp hK with rfl | hKS
  · exact hL
  · exact hSimple K hKS
