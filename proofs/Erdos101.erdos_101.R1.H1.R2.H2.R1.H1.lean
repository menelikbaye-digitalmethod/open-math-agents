import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R1

/-!
# Vertical-line elimination for four-partite rainbow families (`Erdos101.R1.H1.R2.H2.R1.H1`)

Every vertical line `L` in `ℝ²` carrying two distinct points with equal first coordinate `c`
equals `{x : ℝ² | x 0 = c}`. Consequently, distinct vertical lines in `B` are pairwise disjoint,
and choosing one point of `S` from each gives an injection into `S`, so at most `|S|` lines in `B`
are vertical. For `|S| ≥ ⌈2 / η⌉ + 1`, removing them leaves at least `(η / 2) |S|^2` non-vertical
lines in `B`.
-/

namespace OMA.E101_R1_H1_R2_H2_R1_H1

open EuclideanGeometry
open scoped Classical

private lemma eq_of_vertical_mem {L₁ L₂ : AffineSubspace ℝ ℝ²}
    {p₁ q₁ p₂ q₂ r : ℝ²}
    (hL₁ : L₁ = line[ℝ, p₁, q₁]) (hL₂ : L₂ = line[ℝ, p₂, q₂])
    (hne₁ : p₁ ≠ q₁) (hvx₁ : p₁ 0 = q₁ 0)
    (hne₂ : p₂ ≠ q₂) (hvx₂ : p₂ 0 = q₂ 0)
    (hr₁ : r ∈ L₁) (hr₂ : r ∈ L₂) : L₁ = L₂ := by
  have hchar : ∀ (L : AffineSubspace ℝ ℝ²) (p q : ℝ²),
      L = line[ℝ, p, q] → p ≠ q → p 0 = q 0 →
      ∀ x : ℝ², x ∈ L ↔ x 0 = p 0 := by
    intro L p q hL hne hvx x
    rw [hL, mem_affineSpan_pair_iff_exists_lineMap_eq]
    constructor
    · rintro ⟨t, rfl⟩
      simp [AffineMap.lineMap_apply_module, hvx]
      ring
    · intro hx0
      have hy : q 1 - p 1 ≠ 0 := by
        intro h
        apply hne
        ext i
        fin_cases i
        · exact hvx
        · exact (sub_eq_zero.mp h).symm
      refine ⟨(x 1 - p 1) / (q 1 - p 1), ?_⟩
      ext i
      fin_cases i
      · simp [AffineMap.lineMap_apply_module, hvx, hx0]
        ring
      · simp [AffineMap.lineMap_apply_module]
        field_simp [hy]
        ring
  have hc₁ := hchar L₁ p₁ q₁ hL₁ hne₁ hvx₁
  have hc₂ := hchar L₂ p₂ q₂ hL₂ hne₂ hvx₂
  have h1 : r 0 = p₁ 0 := (hc₁ r).mp hr₁
  have h2 : r 0 = p₂ 0 := (hc₂ r).mp hr₂
  apply SetLike.ext
  intro x
  rw [hc₁, hc₂, ← h1, ← h2]

theorem vertical_elimination : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1.H1 := by
  intro η hη
  refine ⟨Nat.ceil (2 / η) + 1, ?_⟩
  intro S W0 W1 W2 W3 hN hW0 _ _ _ _ _ _ _ _ _ _ B hB hBr
  let isNonVert : AffineSubspace ℝ ℝ² → Prop :=
    fun L => ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0
  let B' := B.filter isNonVert
  let V := B.filter (fun L => ¬ isNonVert L)
  have hcard_add : B'.card + V.card = B.card :=
    Finset.card_filter_add_card_filter_not (s := B) isNonVert
  have hV_nonempty : ∀ L ∈ V, ∃ p ∈ S, p ∈ L := by
    intro L hL
    have hLB : L ∈ B := (Finset.mem_filter.mp hL).1
    have hw0 : (W0.filter (fun p => p ∈ L)).Nonempty :=
      Finset.card_pos.mp (by rw [(hBr L hLB).2.1]; decide)
    obtain ⟨p, hp⟩ := hw0
    obtain ⟨hpW0, hpL⟩ := Finset.mem_filter.mp hp
    exact ⟨p, hW0 hpW0, hpL⟩
  have hV_le : V.card ≤ S.card := by
    let f : AffineSubspace ℝ ℝ² → ℝ² := fun L =>
      if h : L ∈ V then (hV_nonempty L h).choose else 0
    have hf_mem : ∀ L ∈ V, f L ∈ S ∧ f L ∈ L := by
      intro L hL
      simpa only [f, dif_pos hL] using (hV_nonempty L hL).choose_spec
    have hmaps : Set.MapsTo f (V : Set (AffineSubspace ℝ ℝ²)) (S : Set ℝ²) :=
      fun L hL => (hf_mem L hL).1
    have hinj : Set.InjOn f (V : Set (AffineSubspace ℝ ℝ²)) := by
      intro L₁ hL₁ L₂ hL₂ heq
      have hLB₁ : L₁ ∈ B := (Finset.mem_filter.mp hL₁).1
      have hLB₂ : L₂ ∈ B := (Finset.mem_filter.mp hL₂).1
      have hnv₁ : ¬ isNonVert L₁ := (Finset.mem_filter.mp hL₁).2
      have hnv₂ : ¬ isNonVert L₂ := (Finset.mem_filter.mp hL₂).2
      simp only [isNonVert, not_forall, not_ne_iff] at hnv₁ hnv₂
      obtain ⟨p₁, _, q₁, _, hp₁, hq₁, hne₁, hvx₁⟩ := hnv₁
      obtain ⟨p₂, _, q₂, _, hp₂, hq₂, hne₂, hvx₂⟩ := hnv₂
      obtain ⟨⟨a₁, _, b₁, _, _, hspan₁⟩, _⟩ := (hBr L₁ hLB₁).1
      obtain ⟨⟨a₂, _, b₂, _, _, hspan₂⟩, _⟩ := (hBr L₂ hLB₂).1
      have hL₁_eq : L₁ = line[ℝ, p₁, q₁] := by
        rw [← hspan₁] at hp₁ hq₁ ⊢
        exact (affineSpan_pair_eq_of_mem_of_mem_of_ne hp₁ hq₁ hne₁).symm
      have hL₂_eq : L₂ = line[ℝ, p₂, q₂] := by
        rw [← hspan₂] at hp₂ hq₂ ⊢
        exact (affineSpan_pair_eq_of_mem_of_mem_of_ne hp₂ hq₂ hne₂).symm
      have hr₁ : f L₁ ∈ L₁ := (hf_mem L₁ hL₁).2
      have hr₂ : f L₁ ∈ L₂ := heq ▸ (hf_mem L₂ hL₂).2
      exact eq_of_vertical_mem hL₁_eq hL₂_eq hne₁ hvx₁ hne₂ hvx₂ hr₁ hr₂
    exact Finset.card_le_card_of_injOn f hmaps hinj
  refine ⟨B', Finset.filter_subset _ _, ?_, fun L hL => (Finset.mem_filter.mp hL).2⟩
  have hS_ge : 2 / η ≤ (S.card : ℝ) := by
    have h1 : (Nat.ceil (2 / η) : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast (by omega : Nat.ceil (2 / η) ≤ S.card)
    exact (Nat.le_ceil (2 / η)).trans h1
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := lt_of_lt_of_le (by positivity) hS_ge
  have hS_le_quad : (S.card : ℝ) ≤ (η / 2) * (S.card : ℝ) ^ 2 := by
    have hmul : 2 ≤ (S.card : ℝ) * η := (div_le_iff₀ hη).mp hS_ge
    nlinarith
  have hV_le_R : (V.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hV_le
  have hadd_R : (B'.card : ℝ) + (V.card : ℝ) = (B.card : ℝ) := by exact_mod_cast hcard_add
  linarith

end OMA.E101_R1_H1_R2_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1.H1 :=
  OMA.E101_R1_H1_R2_H2_R1_H1.vertical_elimination
