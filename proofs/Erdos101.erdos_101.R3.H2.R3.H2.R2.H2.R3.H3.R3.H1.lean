import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R3_H3_R3

-- Step Erdos101.erdos_101.R3.H2.R3.H2.R2.H2.R3.H3.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R3.H2.R2.H2.R3.H3.R3
-- Credit: @josusanmartin
-- Two distinct lines through p meet only in p, so the 4-point lines through p carry pairwise disjoint triples of other points of S.

open EuclideanGeometry

lemma oma_mem_lines {S : Set ℝ²} {L : AffineSubspace ℝ ℝ²} (h : L ∈ linesWithPointsFor 4 S) :
    (∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ affineSpan ℝ {a, b} = L) ∧ ((L : Set ℝ²) ∩ S).ncard = 4 := by
  obtain ⟨⟨a, ha, b, hb, hab, hL⟩, h4⟩ := h
  exact ⟨⟨a, ha, b, hb, hab, hL⟩, h4⟩

lemma oma_line_eq {L : AffineSubspace ℝ ℝ²} {a b p x : ℝ²} (hab : a ≠ b)
    (hL : affineSpan ℝ {a, b} = L) (hp : p ∈ L) (hx : x ∈ L) (hpx : p ≠ x) :
    L = affineSpan ℝ {p, x} := by
  subst hL
  have hcol := collinear_insert_insert_of_mem_affineSpan_pair hp hx
  have h1 := hcol.affineSpan_eq_of_ne (by simp) (by simp) hpx
  have h2 := hcol.affineSpan_eq_of_ne (by simp) (by simp) hab
  exact h2.trans h1.symm

lemma oma_star (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) (p : ℝ²) (hp : p ∈ S)
    (F : Finset (AffineSubspace ℝ ℝ²)) (hFm : ∀ L ∈ F, L ∈ A ∧ p ∈ L) :
    3 * F.card + 1 ≤ S.card := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : AffineSubspace ℝ ℝ² → Finset ℝ²,
      ∀ L, T L = (S.filter (fun x => x ∈ L)).erase p := ⟨_, fun _ => rfl⟩
  have hcard : ∀ L ∈ F, (T L).card = 3 := by
    intro L hL
    obtain ⟨hLA, hpL⟩ := hFm L hL
    have h4 := (oma_mem_lines (hA L hLA)).2
    have hset : ((S.filter (fun x => x ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
      ext x
      simp [and_comm]
    have h4' : (S.filter (fun x => x ∈ L)).card = 4 := by
      rw [← Set.ncard_coe_finset, hset]
      exact h4
    have hpm : p ∈ S.filter (fun x => x ∈ L) := Finset.mem_filter.mpr ⟨hp, hpL⟩
    rw [hT, Finset.card_erase_of_mem hpm, h4']
  have hdisj : ∀ L ∈ F, ∀ L' ∈ F, L ≠ L' → Disjoint (T L) (T L') := by
    intro L hL L' hL' hne
    rw [Finset.disjoint_left]
    intro x hx hx'
    rw [hT] at hx hx'
    obtain ⟨hxp, hxS⟩ := Finset.mem_erase.mp hx
    obtain ⟨_, hxS'⟩ := Finset.mem_erase.mp hx'
    have hxL := (Finset.mem_filter.mp hxS).2
    have hxL' := (Finset.mem_filter.mp hxS').2
    obtain ⟨hLA, hpL⟩ := hFm L hL
    obtain ⟨hLA', hpL'⟩ := hFm L' hL'
    obtain ⟨a, _, b, _, hab, hLe⟩ := (oma_mem_lines (hA L hLA)).1
    obtain ⟨a', _, b', _, hab', hLe'⟩ := (oma_mem_lines (hA L' hLA')).1
    exact hne ((oma_line_eq hab hLe hpL hxL (Ne.symm hxp)).trans
      (oma_line_eq hab' hLe' hpL' hxL' (Ne.symm hxp)).symm)
  have hsub : F.biUnion T ⊆ S.erase p := by
    intro x hx
    obtain ⟨L, _, hxT⟩ := Finset.mem_biUnion.mp hx
    rw [hT] at hxT
    obtain ⟨hxp, hxS⟩ := Finset.mem_erase.mp hxT
    exact Finset.mem_erase.mpr ⟨hxp, (Finset.mem_filter.mp hxS).1⟩
  have hcb : (F.biUnion T).card = ∑ L ∈ F, (T L).card :=
    Finset.card_biUnion (fun L hL L' hL' hne => hdisj L hL L' hL' hne)
  have hsum : ∑ L ∈ F, (T L).card = 3 * F.card := by
    rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul]
    ring
  have hle := Finset.card_le_card hsub
  rw [hcb, hsum, Finset.card_erase_of_mem hp] at hle
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨p, hp⟩
  omega

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R3_H3_R3.H1 := by
  classical
  intro S _ A hA p hp
  exact oma_star S A hA p hp _ (fun L hL => Finset.mem_filter.mp hL)
