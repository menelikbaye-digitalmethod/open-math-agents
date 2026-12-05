import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R1

-- Step Erdos101.erdos_101.R3.H2.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R1.H2.R2_H2_R1
-- Credit: @Oceanswave

open EuclideanGeometry

private lemma mem_vertical_line {p q r : ℝ²} (hpq : p ≠ q) (hpq0 : p 0 = q 0) (hr0 : r 0 = p 0) :
    r ∈ line[ℝ, p, q] := by
  have h1 : q 1 - p 1 ≠ 0 := by
    intro h
    apply hpq
    ext i
    fin_cases i
    · exact hpq0
    · change p 1 = q 1; linarith
  set t : ℝ := (r 1 - p 1) / (q 1 - p 1)
  have hlm : AffineMap.lineMap p q t = r := by
    rw [AffineMap.lineMap_apply_module]
    ext i
    fin_cases i
    · change (1 - t) * p 0 + t * q 0 = r 0
      rw [← hpq0, hr0]
      ring
    · change (1 - t) * p 1 + t * q 1 = r 1
      dsimp only [t]
      field_simp [h1]
      ring
  rw [← hlm]
  exact AffineMap.lineMap_mem_affineSpan_pair t p q

private lemma vertical_line_eq {p₁ q₁ p₂ q₂ : ℝ²} (h1 : p₁ ≠ q₁) (h2 : p₂ ≠ q₂)
    (hpq1 : p₁ 0 = q₁ 0) (hpq2 : p₂ 0 = q₂ 0) (h0 : p₁ 0 = p₂ 0) :
    line[ℝ, p₁, q₁] = line[ℝ, p₂, q₂] := by
  apply le_antisymm
  · rw [affineSpan_le]
    intro r hr
    rcases hr with rfl | rfl
    · exact mem_vertical_line h2 hpq2 h0
    · exact mem_vertical_line h2 hpq2 (hpq1.symm.trans h0)
  · rw [affineSpan_le]
    intro r hr
    rcases hr with rfl | rfl
    · exact mem_vertical_line h1 hpq1 h0.symm
    · exact mem_vertical_line h1 hpq1 (hpq2.symm.trans h0.symm)

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R1.H1 := by
  classical
  intro S0 S1 hdisj A
  set F := A.filter (fun L => ∃ p ∈ S0, ∃ q ∈ S1, L = line[ℝ, p, q] ∧ p 0 = q 0)
  let f : AffineSubspace ℝ ℝ² → ℝ² := fun L =>
    if h : ∃ p ∈ S0, ∃ q ∈ S1, L = line[ℝ, p, q] ∧ p 0 = q 0 then
      Classical.choose h
    else 0
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro L hL
    have hex := (Finset.mem_filter.mp hL).2
    dsimp only [f]
    rw [dif_pos hex]
    exact (Classical.choose_spec hex).1
  · intro L₁ hL₁ L₂ hL₂ heq
    have hex₁ := (Finset.mem_filter.mp hL₁).2
    have hex₂ := (Finset.mem_filter.mp hL₂).2
    dsimp only [f] at heq
    rw [dif_pos hex₁, dif_pos hex₂] at heq
    obtain ⟨hp₁, q₁, hq₁, hL₁eq, h0₁⟩ := Classical.choose_spec hex₁
    obtain ⟨hp₂, q₂, hq₂, hL₂eq, h0₂⟩ := Classical.choose_spec hex₂
    have hne₁ : Classical.choose hex₁ ≠ q₁ := fun h =>
      Finset.disjoint_left.mp hdisj hp₁ (h ▸ hq₁)
    have hne₂ : Classical.choose hex₂ ≠ q₂ := fun h =>
      Finset.disjoint_left.mp hdisj hp₂ (h ▸ hq₂)
    rw [hL₁eq, hL₂eq]
    exact vertical_line_eq hne₁ hne₂ h0₁ h0₂ (congrArg (fun v : ℝ² => v 0) heq)
