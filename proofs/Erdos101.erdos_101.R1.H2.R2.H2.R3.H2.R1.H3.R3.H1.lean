import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H2_R1_H3_R3

open EuclideanGeometry Finset
open scoped Classical

private lemma finrank_dir_pair {a b : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b) :
    Module.finrank ℝ (affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 2)))).direction = 1 := by
  rw [direction_affineSpan, vectorSpan_pair]
  exact finrank_span_singleton (vsub_ne_zero.mpr hab)

private lemma span_pair_eq {a b p q : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b) (hpq : p ≠ q)
    (hp : p ∈ affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 2))))
    (hq : q ∈ affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 2)))) :
    affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2))) =
      affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hle : affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2))) ≤
      affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [affineSpan_le]
    intro x hx
    rcases hx with rfl | rfl
    · exact hp
    · exact hq
  have hdir_eq : (affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2)))).direction =
      (affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 2)))).direction := by
    apply Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle)
    rw [finrank_dir_pair hpq, finrank_dir_pair hab]
  have hp_span : p ∈ affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2))) :=
    subset_affineSpan ℝ _ (by simp)
  ext x
  rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hp_span,
      ← AffineSubspace.vsub_right_mem_direction_iff_mem hp, hdir_eq]

private lemma exists_three_others {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} {p : EuclideanSpace ℝ (Fin 2)}
    (hL : L ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2))))
    (hpS : p ∈ S) (hpL : p ∈ L) :
    ∃ T : Finset (EuclideanSpace ℝ (Fin 2)), T ⊆ S.erase p ∧ (∀ q ∈ T, q ∈ L) ∧ T.card = 3 := by
  have h4 : ((L : Set (EuclideanSpace ℝ (Fin 2))) ∩ (S : Set (EuclideanSpace ℝ (Fin 2)))).ncard = 4 :=
    hL.2
  have hset : (↑(S.filter (fun q => q ∈ L)) : Set (EuclideanSpace ℝ (Fin 2))) =
      (L : Set (EuclideanSpace ℝ (Fin 2))) ∩ (S : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext x
    simp [and_comm]
  have hcard : (S.filter (fun q => q ∈ L)).card = 4 := by
    rw [← Set.ncard_coe_finset, hset, h4]
  have hp_mem : p ∈ S.filter (fun q => q ∈ L) := Finset.mem_filter.mpr ⟨hpS, hpL⟩
  refine ⟨(S.filter (fun q => q ∈ L)).erase p, ?_, ?_, ?_⟩
  · intro q hq
    rcases Finset.mem_erase.mp hq with ⟨hqp, hqS⟩
    exact Finset.mem_erase.mpr ⟨hqp, (Finset.mem_filter.mp hqS).1⟩
  · intro q hq
    exact (Finset.mem_filter.mp (Finset.mem_erase.mp hq).2).2
  · rw [Finset.card_erase_of_mem hp_mem, hcard]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H2_R1_H3_R3.H1 := by
  intro S _ A hA p hpS
  let Ap := A.filter (fun L => p ∈ L)
  let pick : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) → Finset (EuclideanSpace ℝ (Fin 2)) := fun L =>
    if h : L ∈ Ap then Classical.choose (exists_three_others (hA L (Finset.mem_filter.mp h).1)
      hpS (Finset.mem_filter.mp h).2) else ∅
  have hpick : ∀ L (h : L ∈ Ap),
      pick L ⊆ S.erase p ∧ (∀ q ∈ pick L, q ∈ L) ∧ (pick L).card = 3 := by
    intro L h
    simp only [pick, dif_pos h]
    exact Classical.choose_spec (exists_three_others (hA L (Finset.mem_filter.mp h).1)
      hpS (Finset.mem_filter.mp h).2)
  have hdisj : Set.PairwiseDisjoint
      (Ap : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))) pick := by
    intro L₁ hL₁ L₂ hL₂ hne
    change Disjoint (pick L₁) (pick L₂)
    rw [Finset.disjoint_left]
    intro q hq₁ hq₂
    have hsub₁ := (hpick L₁ hL₁).1
    have hq₁L : q ∈ (L₁ : Set (EuclideanSpace ℝ (Fin 2))) := (hpick L₁ hL₁).2.1 q hq₁
    have hq₂L : q ∈ (L₂ : Set (EuclideanSpace ℝ (Fin 2))) := (hpick L₂ hL₂).2.1 q hq₂
    have hqp : q ≠ p := (Finset.mem_erase.mp (hsub₁ hq₁)).1
    have h1 : L₁ ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2))) :=
      hA L₁ (Finset.mem_filter.mp hL₁).1
    have h2 : L₂ ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2))) :=
      hA L₂ (Finset.mem_filter.mp hL₂).1
    obtain ⟨a₁, _, b₁, _, hab₁, rfl⟩ := h1.1
    obtain ⟨a₂, _, b₂, _, hab₂, rfl⟩ := h2.1
    have hp₁ : p ∈ affineSpan ℝ ({a₁, b₁} : Set (EuclideanSpace ℝ (Fin 2))) :=
      (Finset.mem_filter.mp hL₁).2
    have hp₂ : p ∈ affineSpan ℝ ({a₂, b₂} : Set (EuclideanSpace ℝ (Fin 2))) :=
      (Finset.mem_filter.mp hL₂).2
    have e1 : affineSpan ℝ ({q, p} : Set (EuclideanSpace ℝ (Fin 2))) =
        affineSpan ℝ ({a₁, b₁} : Set (EuclideanSpace ℝ (Fin 2))) := span_pair_eq hab₁ hqp hq₁L hp₁
    have e2 : affineSpan ℝ ({q, p} : Set (EuclideanSpace ℝ (Fin 2))) =
        affineSpan ℝ ({a₂, b₂} : Set (EuclideanSpace ℝ (Fin 2))) := span_pair_eq hab₂ hqp hq₂L hp₂
    exact hne (e1.symm.trans e2)
  have hsub : Ap.biUnion pick ⊆ S.erase p :=
    Finset.biUnion_subset.mpr fun L hL => (hpick L hL).1
  calc
    3 * Ap.card + 1 = (∑ _L ∈ Ap, 3) + 1 := by simp [mul_comm]
    _ = (∑ L ∈ Ap, (pick L).card) + 1 := by
        congr 1
        exact Finset.sum_congr rfl fun L hL => (hpick L hL).2.2.symm
    _ = (Ap.biUnion pick).card + 1 := by rw [Finset.card_biUnion hdisj]
    _ ≤ (S.erase p).card + 1 := Nat.add_le_add_right (Finset.card_le_card hsub) 1
    _ = S.card := by rw [Finset.card_erase_add_one hpS]
