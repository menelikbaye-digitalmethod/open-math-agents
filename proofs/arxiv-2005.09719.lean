import OMAStatements.S_arxiv_2005_09719

namespace OMA.S_arxiv_2005_09719

variable {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]

private theorem contains_iff {x : P} {I : Finset P} :
    I ∈ Contains x ↔ Downward I ∧ x ∈ I := by
  simp [Contains]

private theorem omits_iff {x : P} {I : Finset P} :
    I ∈ Omits x ↔ Downward I ∧ x ∉ I := by
  simp [Omits]

private theorem total_ideals (x : P) :
    (Contains x).card + (Omits x).card =
      ((by classical exact Finset.univ.filter Downward) : Finset (Finset P)).card := by
  classical
  have e₁ : Contains x = (Finset.univ.filter Downward).filter (fun I => x ∈ I) := by
    ext I
    simp [contains_iff]
  have e₂ : Omits x = (Finset.univ.filter Downward).filter (fun I => x ∉ I) := by
    ext I
    simp [omits_iff]
  rw [e₁, e₂, Finset.card_filter_add_card_filter_not]

private theorem insert_ideal {y : P} {I : Finset P} (hI : Downward I)
    (hbelow : ∀ a < y, a ∈ I) : insert y I ∈ Contains y := by
  refine contains_iff.mpr ⟨?_, Finset.mem_insert_self _ _⟩
  intro a b hab hb
  rcases Finset.mem_insert.mp hb with rfl | hb
  · rcases eq_or_lt_of_le hab with rfl | ha
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (hbelow _ ha)
  · exact Finset.mem_insert_of_mem (hI hab hb)

omit [PartialOrder P] [Fintype P] in
private theorem insert_inj (y : P) {I J : Finset P} (hi : y ∉ I) (hj : y ∉ J)
    (he : insert y I = insert y J) : I = J := by
  have h := congrArg (fun K : Finset P => K.erase y) he
  simpa [hi, hj] using h

private theorem two_below (gap : ∀ x : P, Low x ∨ High x)
    (y : P) (hy : Low y) (hmin : ∀ z < y, ¬ Low z) :
    ∃ a b, a ≠ b ∧ a ⋖ y ∧ b ⋖ y := by
  classical
  by_contra! h
  change 2 * (Contains y).card < (Omits y).card at hy
  by_cases hz : ∃ z, z ⋖ y
  · obtain ⟨z, hzy⟩ := hz
    have below (a : P) (ha : a < y) : a ≤ z := by
      obtain ⟨b, hab, hby⟩ := exists_le_covBy_of_lt ha
      have he : b = z := by_contra fun hne => h b z hne hby hzy
      exact he ▸ hab
    have zhigh : High z := (gap z).resolve_left (hmin z hzy.lt)
    change 2 * (Omits z).card < (Contains z).card at zhigh
    have hsub : Contains y ⊆ Contains z := by
      intro I hi
      obtain ⟨hI, hmem⟩ := contains_iff.mp hi
      exact contains_iff.mpr ⟨hI, hI hzy.lt.le hmem⟩
    have hcount : ((Contains z) \ (Contains y)).card ≤ (Contains y).card := by
      apply Finset.card_le_card_of_injOn (insert y)
      · intro I hi
        have ⟨hzI, hnot⟩ := Finset.mem_sdiff.mp hi
        have ⟨hI, hzmem⟩ := contains_iff.mp hzI
        exact insert_ideal hI fun a ha => hI (below a ha) hzmem
      · intro I hI J hJ he
        have missing {K : Finset P} (hK : K ∈ Contains z \ Contains y) : y ∉ K := by
          obtain ⟨hzK, hyK⟩ := Finset.mem_sdiff.mp hK
          exact fun hm => hyK (contains_iff.mpr ⟨(contains_iff.mp hzK).1, hm⟩)
        exact insert_inj y (missing hI) (missing hJ) he
    have hs := Finset.card_sdiff_add_card_eq_card hsub
    have htot := (total_ideals y).trans (total_ideals z).symm
    omega
  · have hcount : (Omits y).card ≤ (Contains y).card := by
      apply Finset.card_le_card_of_injOn (insert y)
      · intro I hi
        apply insert_ideal (omits_iff.mp hi).1
        intro a ha
        obtain ⟨b, _, hby⟩ := exists_le_covBy_of_lt ha
        exact (hz ⟨b, hby⟩).elim
      · intro I hi J hj he
        exact insert_inj y (omits_iff.mp hi).2 (omits_iff.mp hj).2 he
    omega

private theorem erase_ideal {y : P} {I : Finset P} (hI : Downward I)
    (habove : ∀ a, y < a → a ∉ I) : I.erase y ∈ Omits y := by
  refine omits_iff.mpr ⟨?_, Finset.notMem_erase _ _⟩
  intro a b hab hb
  obtain ⟨hne, hb⟩ := Finset.mem_erase.mp hb
  refine Finset.mem_erase.mpr ⟨?_, hI hab hb⟩
  intro he
  subst a
  exact habove _ (lt_of_le_of_ne hab hne.symm) hb

omit [PartialOrder P] [Fintype P] in
private theorem erase_inj (y : P) {I J : Finset P} (hi : y ∈ I) (hj : y ∈ J)
    (he : I.erase y = J.erase y) : I = J := by
  have h := congrArg (insert y) he
  simpa [Finset.insert_erase hi, Finset.insert_erase hj] using h

private theorem two_above (gap : ∀ x : P, Low x ∨ High x)
    (x : P) (hx : High x) (hmax : ∀ z, x < z → ¬ High z) :
    ∃ a b, a ≠ b ∧ x ⋖ a ∧ x ⋖ b := by
  classical
  by_contra! h
  change 2 * (Omits x).card < (Contains x).card at hx
  by_cases hz : ∃ z, x ⋖ z
  · obtain ⟨z, hxz⟩ := hz
    have above (a : P) (ha : x < a) : z ≤ a := by
      obtain ⟨b, hxb, hba⟩ := exists_covBy_le_of_lt ha
      have he : b = z := by_contra fun hne => h b z hne hxb hxz
      exact he ▸ hba
    have zlow : Low z := (gap z).resolve_right (hmax z hxz.lt)
    change 2 * (Contains z).card < (Omits z).card at zlow
    have hsub : Omits x ⊆ Omits z := by
      intro I hi
      obtain ⟨hI, hmem⟩ := omits_iff.mp hi
      exact omits_iff.mpr ⟨hI, fun hzI => hmem (hI hxz.lt.le hzI)⟩
    have hcount : ((Omits z) \ (Omits x)).card ≤ (Omits x).card := by
      apply Finset.card_le_card_of_injOn (fun I => I.erase x)
      · intro I hi
        have ⟨hzI, _⟩ := Finset.mem_sdiff.mp hi
        have ⟨hI, hzmem⟩ := omits_iff.mp hzI
        exact erase_ideal hI fun a ha haI => hzmem (hI (above a ha) haI)
      · intro I hI J hJ he
        have present {K : Finset P} (hK : K ∈ Omits z \ Omits x) : x ∈ K := by
          obtain ⟨hzK, hxK⟩ := Finset.mem_sdiff.mp hK
          by_contra hn
          exact hxK (omits_iff.mpr ⟨(omits_iff.mp hzK).1, hn⟩)
        exact erase_inj x (present hI) (present hJ) he
    have hs := Finset.card_sdiff_add_card_eq_card hsub
    have htot := (total_ideals x).trans (total_ideals z).symm
    omega
  · have hcount : (Contains x).card ≤ (Omits x).card := by
      apply Finset.card_le_card_of_injOn (fun I => I.erase x)
      · intro I hi
        apply erase_ideal (contains_iff.mp hi).1
        intro a ha
        obtain ⟨b, hxb, _⟩ := exists_covBy_le_of_lt ha
        exact (hz ⟨b, hxb⟩).elim
      · intro I hi J hj he
        exact erase_inj x (contains_iff.mp hi).2 (contains_iff.mp hj).2 he
    omega

end OMA.S_arxiv_2005_09719

open OMA.S_arxiv_2005_09719 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2005_09719.main := by
  intro P _ _ _ gap
  exact ⟨two_below gap, two_above gap⟩
