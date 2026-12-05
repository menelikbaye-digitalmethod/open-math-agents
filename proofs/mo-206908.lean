import OMAStatements.S_mo_206908

open OMA.S_mo_206908

private theorem concurrentTriples_eq : concurrentTriples = excludedTriples := by
  decide +kernel

private theorem excluded_card (T : excludedTriples) : T.val.card = 3 := by
  have h : ∀ U : excludedTriples, U.val.card = 3 := by decide +kernel
  exact h T

private theorem excluded_inter_card (T U : excludedTriples) (hne : T ≠ U) :
    (T.val ∩ U.val).card ≤ 1 := by
  have h : ∀ A B : excludedTriples, A ≠ B → (A.val ∩ B.val).card ≤ 1 := by decide +kernel
  exact h T U hne

private def independent (I : Finset (Fin 13)) : Prop :=
  I.card ≤ 3 ∧ ∀ T ∈ excludedTriples, ¬ T ⊆ I

private theorem independent_subset {I J : Finset (Fin 13)} (hJ : independent J) (hIJ : I ⊆ J) :
    independent I :=
  ⟨(Finset.card_le_card hIJ).trans hJ.1, fun T hT hTI => hJ.2 T hT (hTI.trans hIJ)⟩

private theorem independent_of_small {I : Finset (Fin 13)} (hI : I.card < 3) : independent I := by
  refine ⟨hI.le, fun T hT hTI => ?_⟩
  exact (not_le_of_gt hI) ((excluded_card ⟨T, hT⟩).symm ▸ Finset.card_le_card hTI)

private theorem independent_triple {I : Finset (Fin 13)} (hI : I.card = 3) :
    independent I ↔ I ∉ excludedTriples := by
  refine ⟨fun h hmem => h.2 I hmem (Finset.Subset.refl _), fun h => ⟨hI.le, ?_⟩⟩
  intro T hT hTI
  have heq := Finset.eq_of_subset_of_card_le hTI (hI.trans (excluded_card ⟨T, hT⟩).symm).le
  exact h (heq ▸ hT)

-- At most one extension of a fixed pair can be excluded.
private theorem independent_insert_pair {I : Finset (Fin 13)} (hI : I.card = 2)
    {a b : Fin 13} (ha : a ∉ I) (hb : b ∉ I) (hab : a ≠ b) :
    independent (insert a I) ∨ independent (insert b I) := by
  rw [independent_triple (by rw [Finset.card_insert_of_notMem ha, hI]),
      independent_triple (by rw [Finset.card_insert_of_notMem hb, hI])]
  by_contra! h
  have hne : insert a I ≠ insert b I := by
    intro heq
    have : a ∈ insert b I := heq ▸ Finset.mem_insert_self a I
    exact (Finset.mem_insert.mp this).elim hab ha
  have hle : I ⊆ insert a I ∩ insert b I :=
    fun x hx => Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hx, Finset.mem_insert_of_mem hx⟩
  have hcard := excluded_inter_card ⟨insert a I, h.1⟩ ⟨insert b I, h.2⟩
    (fun heq => hne (congrArg Subtype.val heq))
  exact (by decide : ¬ (2 : ℕ) ≤ 1) (hI ▸ (Finset.card_le_card hle).trans hcard)

private theorem independent_augment {I J : Finset (Fin 13)}
    (_hI : independent I) (hJ : independent J) (hcard : I.card < J.card) :
    ∃ e ∈ J, e ∉ I ∧ independent (insert e I) := by
  obtain ⟨a, haJ, haI⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  by_cases hIJ : I ⊆ J
  · exact ⟨a, haJ, haI, independent_subset hJ (Finset.insert_subset haJ hIJ)⟩
  by_cases hsmall : I.card < 2
  · refine ⟨a, haJ, haI, independent_of_small ?_⟩
    rw [Finset.card_insert_of_notMem haI]
    omega
  have hj := hJ.1
  have hi : I.card = 2 := by omega
  have hinter : (I ∩ J).card < I.card := by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, ?_⟩)
    intro heq
    apply hIJ
    rw [← heq]
    exact Finset.inter_subset_right
  have hdiff : 1 < (J \ I).card := by
    have h := Finset.card_sdiff_add_card_inter J I
    rw [Finset.inter_comm J I] at h
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hdiff
  obtain ⟨hxJ, hxI⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hyJ, hyI⟩ := Finset.mem_sdiff.mp hy
  exact (independent_insert_pair hi hxI hyI hxy).elim
    (fun hx' => ⟨x, hxJ, hxI, hx'⟩) (fun hy' => ⟨y, hyJ, hyI, hy'⟩)

theorem OMA.solution : type_of% @OMA.S_mo_206908.main := by
  let N : IndepMatroid (Fin 13) := IndepMatroid.ofFinset Set.univ independent
    (independent_of_small (by decide))
    (fun ⦃_ _⦄ hJ hIJ => independent_subset hJ hIJ)
    (fun ⦃_ _⦄ hI hJ hcard => independent_augment hI hJ hcard)
    (fun ⦃_⦄ _ => Set.subset_univ _)
  let M := N.matroid
  have hIndep (B : Finset (Fin 13)) : M.Indep (↑B : Set (Fin 13)) ↔ independent B :=
    IndepMatroid.matroid_indep_iff.trans (IndepMatroid.ofFinset_indep ..)
  have base_of_triple (B : Finset (Fin 13)) (hB : B.card = 3) (hmem : B ∉ excludedTriples) :
      M.IsBase (↑B : Set (Fin 13)) := by
    apply ((hIndep B).mpr ((independent_triple hB).mpr hmem)).isBase_of_maximal
    intro C hC hBC
    obtain ⟨T, hT⟩ := C.toFinite.exists_finset_coe
    subst C
    have hTcard := ((hIndep T).mp hC).1
    have heq : B = T := Finset.eq_of_subset_of_card_le (Finset.coe_subset.mp hBC) (hB ▸ hTcard)
    exact congrArg (fun S : Finset (Fin 13) => (S : Set (Fin 13))) heq
  have hRank : M.eRank = 3 := by
    have hB := base_of_triple {0, 1, 3} (by decide) (by decide)
    rw [← hB.encard_eq_eRank, Set.encard_coe_eq_coe_finsetCard]
    decide
  refine ⟨M, ?_, rfl, hRank, ?_⟩
  · intro B
    rw [concurrentTriples_eq]
    exact hIndep B
  · intro B
    refine ⟨fun hB => ?_, fun h => base_of_triple B h.1 h.2⟩
    have hcard : B.card = 3 := by
      have h := hB.encard_eq_eRank
      rw [hRank, Set.encard_coe_eq_coe_finsetCard] at h
      exact_mod_cast h
    exact ⟨hcard, (independent_triple hcard).mp ((hIndep B).mp hB.indep)⟩
