import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2_H3_R2

-- Step Erdos101.erdos_101.R2.H1.R1.H1.R2.H2.R2.H3.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R2.H1.R1.H1.R2.H2.R2.H3.R2
-- Credit: @theopavlove

open EuclideanGeometry Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2_H3_R2.H1 := by
  intro S S1 S2 S3 hdis T' hinj hmem
  obtain ⟨hd12, hd13, hd23⟩ := hdis
  -- component facts, plus pairwise distinctness from the three disjointness hypotheses
  have facts : ∀ e ∈ T',
      ((e.1 : ℝ²) ∈ S1 ∧ (e.2.1 : ℝ²) ∈ S2 ∧ (e.2.2 : ℝ²) ∈ S3 ∧
        (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ∧
      (e.2.1 : ℝ²) ≠ (e.1 : ℝ²) ∧ (e.2.2 : ℝ²) ≠ (e.1 : ℝ²) ∧
      (e.2.2 : ℝ²) ≠ (e.2.1 : ℝ²) := by
    intro e he
    obtain ⟨hx, hy, hz, hcol⟩ := hmem e he
    refine ⟨⟨hx, hy, hz, hcol⟩, ?_, ?_, ?_⟩
    · intro h
      exact absurd (by rw [h] at hy; exact hy) (Finset.disjoint_left.mp hd12 hx)
    · intro h
      exact absurd (by rw [h] at hz; exact hz) (Finset.disjoint_left.mp hd13 hx)
    · intro h
      exact absurd (by rw [h] at hz; exact hz) (Finset.disjoint_left.mp hd23 hy)
  -- first bound: e maps injectively to (first, second) components
  constructor
  · have hinj1 : Set.InjOn (fun e : S × S × S => ((e.1 : ℝ²), (e.2.1 : ℝ²)))
        (T' : Set (S × S × S)) := by
      intro e he e' he' hgg
      have h1 : (e.1 : ℝ²) = (e'.1 : ℝ²) := congrArg Prod.fst hgg
      have h2 : (e.2.1 : ℝ²) = (e'.2.1 : ℝ²) := congrArg Prod.snd hgg
      exact hinj he he' (by
        show line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] = line[ℝ, (e'.1 : ℝ²), (e'.2.1 : ℝ²)]
        rw [h1, h2])
    have hsub1 : T'.image (fun e : S × S × S => ((e.1 : ℝ²), (e.2.1 : ℝ²))) ⊆ S1 ×ˢ S2 := by
      intro p hp
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨⟨hx, hy, _, _⟩, _, _, _⟩ := facts e he
      exact Finset.mem_product.mpr ⟨hx, hy⟩
    calc T'.card = (T'.image (fun e : S × S × S => ((e.1 : ℝ²), (e.2.1 : ℝ²)))).card :=
          (Finset.card_image_of_injOn hinj1).symm
      _ ≤ (S1 ×ˢ S2).card := Finset.card_le_card hsub1
      _ = S1.card * S2.card := Finset.card_product S1 S2
  · constructor
    · -- second bound: e maps injectively to (first, third) components
      have hinj2 : Set.InjOn (fun e : S × S × S => ((e.1 : ℝ²), (e.2.2 : ℝ²)))
          (T' : Set (S × S × S)) := by
        intro e he e' he' hgg
        have h1 : (e.1 : ℝ²) = (e'.1 : ℝ²) := congrArg Prod.fst hgg
        have h2 : (e.2.2 : ℝ²) = (e'.2.2 : ℝ²) := congrArg Prod.snd hgg
        obtain ⟨⟨_, _, _, hcol⟩, _, hxz, _⟩ := facts e he
        obtain ⟨⟨_, _, _, hcol'⟩, _, hxz', _⟩ := facts e' he'
        have hL1 : line[ℝ, (e.1 : ℝ²), (e.2.2 : ℝ²)] = line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] :=
          affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair _ _ _) hcol hxz.symm
        have hL2 : line[ℝ, (e'.1 : ℝ²), (e'.2.2 : ℝ²)] = line[ℝ, (e'.1 : ℝ²), (e'.2.1 : ℝ²)] :=
          affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair _ _ _) hcol' hxz'.symm
        exact hinj he he' (by
          show line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] = line[ℝ, (e'.1 : ℝ²), (e'.2.1 : ℝ²)]
          rw [hL1.symm, h1, h2, hL2])
      have hsub2 : T'.image (fun e : S × S × S => ((e.1 : ℝ²), (e.2.2 : ℝ²))) ⊆ S1 ×ˢ S3 := by
        intro p hp
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨⟨hx, _, hz, _⟩, _, _, _⟩ := facts e he
        exact Finset.mem_product.mpr ⟨hx, hz⟩
      calc T'.card = (T'.image (fun e : S × S × S => ((e.1 : ℝ²), (e.2.2 : ℝ²)))).card :=
            (Finset.card_image_of_injOn hinj2).symm
        _ ≤ (S1 ×ˢ S3).card := Finset.card_le_card hsub2
        _ = S1.card * S3.card := Finset.card_product S1 S3
    · -- third bound: e maps injectively to (second, third) components
      have hinj3 : Set.InjOn (fun e : S × S × S => ((e.2.1 : ℝ²), (e.2.2 : ℝ²)))
          (T' : Set (S × S × S)) := by
        intro e he e' he' hgg
        have h2 : (e.2.1 : ℝ²) = (e'.2.1 : ℝ²) := congrArg Prod.fst hgg
        have h3 : (e.2.2 : ℝ²) = (e'.2.2 : ℝ²) := congrArg Prod.snd hgg
        obtain ⟨⟨_, _, _, hcol⟩, _, _, hyz⟩ := facts e he
        obtain ⟨⟨_, _, _, hcol'⟩, _, _, _⟩ := facts e' he'
        have hLa : line[ℝ, (e.2.1 : ℝ²), (e.2.2 : ℝ²)] = line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] :=
          affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair _ _ _) hcol hyz.symm
        have hLb : line[ℝ, (e'.2.1 : ℝ²), (e'.2.2 : ℝ²)] = line[ℝ, (e'.1 : ℝ²), (e'.2.1 : ℝ²)] :=
          affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair _ _ _) hcol'
            (by rw [← h2, ← h3]; exact hyz.symm)
        exact hinj he he' (by
          show line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] = line[ℝ, (e'.1 : ℝ²), (e'.2.1 : ℝ²)]
          rw [hLa.symm, h2, h3, hLb])
      have hsub3 : T'.image (fun e : S × S × S => ((e.2.1 : ℝ²), (e.2.2 : ℝ²))) ⊆ S2 ×ˢ S3 := by
        intro p hp
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨⟨_, hy, hz, _⟩, _, _, _⟩ := facts e he
        exact Finset.mem_product.mpr ⟨hy, hz⟩
      calc T'.card = (T'.image (fun e : S × S × S => ((e.2.1 : ℝ²), (e.2.2 : ℝ²)))).card :=
            (Finset.card_image_of_injOn hinj3).symm
        _ ≤ (S2 ×ˢ S3).card := Finset.card_le_card hsub3
        _ = S2.card * S3.card := Finset.card_product S2 S3
