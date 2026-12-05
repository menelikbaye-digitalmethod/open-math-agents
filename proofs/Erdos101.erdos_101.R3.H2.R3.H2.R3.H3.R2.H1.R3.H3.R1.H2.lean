import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3_H3_R1

/-! Cardinality bounds for the three line pencils of a shared-anchor slice. -/

open EuclideanGeometry Finset

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3_H3_R1.H2 := by
  classical
  intro T B S W v w a hcap hBT hS ha hW
  have pencil (t : ℝ²) (clean : ∀ u ∈ S, ∀ p ∈ T \ B, ∀ q ∈ T \ B,
      p ≠ q → p ∈ line[ℝ, t, u] → q ∈ line[ℝ, t, u] → Disjoint (W p) (W q)) :
      (S.image (fun u => line[ℝ, t, u])).card = S.card := by
    apply card_image_of_injOn
    intro p hp q hq heq
    by_contra hne
    have hqline : q ∈ line[ℝ, t, p] := by
      change line[ℝ, t, p] = line[ℝ, t, q] at heq
      rw [heq]
      exact right_mem_affineSpan_pair ℝ t q
    have hd := clean p hp p (hS hp) q (hS hq) hne (right_mem_affineSpan_pair ℝ t p) hqline
    exact Finset.disjoint_left.mp hd (hW p hp).1 (hW q hq).1
  refine ⟨pencil v (fun u hu => (hW u hu).2.2.1),
    pencil w (fun u hu => (hW u hu).2.2.2), ?_⟩
  apply card_le_mul_card_image
  intro L hL
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hL
  obtain ⟨b, hb, hba, huab⟩ := (hW u hu).2.1
  have hua : u ≠ a := fun e => (mem_sdiff.mp (hS hu)).2 (e ▸ ha)
  have heq := affineSpan_pair_eq_of_right_mem_of_ne huab hua
  by_contra! hlarge
  obtain ⟨X, hX, hthree⟩ := exists_subset_card_eq (show 3 ≤ _ from hlarge)
  have hXout : X ⊆ T \ B := hX.trans ((filter_subset _ S).trans hS)
  have outside (p : ℝ²) (hp : p ∈ B) : p ∉ X := fun hx => (mem_sdiff.mp (hXout hx)).2 hp
  let Z := insert b (insert a X)
  have hfive : Z.card = 5 := by simp [Z, hba, outside a ha, outside b hb, hthree]
  have hZT : Z ⊆ T := insert_subset (hBT hb) (insert_subset (hBT ha) (hXout.trans sdiff_subset))
  apply hcap (Z : Set ℝ²) (coe_subset.mpr hZT) Z.finite_toSet (by simpa using hfive)
  apply (collinear_iff_exists_forall_eq_smul_vadd (Z : Set ℝ²)).mpr
  refine ⟨a, b -ᵥ a, ?_⟩
  intro p hp
  have hpab : p ∈ line[ℝ, a, b] := by
    change p ∈ insert b (insert a X) at hp
    simp only [mem_insert] at hp
    rcases hp with h | h | hx
    · exact h ▸ right_mem_affineSpan_pair ℝ a b
    · exact h ▸ left_mem_affineSpan_pair ℝ a b
    · have hline : line[ℝ, a, p] = line[ℝ, a, u] := (mem_filter.mp (hX hx)).2
      rw [← heq, ← hline]
      exact right_mem_affineSpan_pair ℝ a p
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hpab
  exact ⟨r, hr.symm⟩
