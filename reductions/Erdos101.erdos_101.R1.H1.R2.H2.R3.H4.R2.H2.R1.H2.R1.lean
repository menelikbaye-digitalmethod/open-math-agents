import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R2_H2_R1

-- Reduction Erdos101.erdos_101.R1.H1.R2.H2.R3.H4.R2.H2.R1.H2.R1 of step Erdos101.erdos_101.R1.H1.R2.H2.R3.H4.R2.H2.R1.H2
-- Credit: @Cameron-Lyons

/-! Extract four centers in general position and express the remaining inverse problem using
canonical joins to the two companion colors. -/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R2_H2_R1_H2_R1

open EuclideanGeometry MvPolynomial Finset
open scoped Classical

/-- In a dense incidence relation, four centers in projective general position
have a common neighborhood of linear size. At each choice of a center, the
lines joining earlier centers exclude at most four points each. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ (S W Z : Finset ℝ²) (R : ℝ² → ℝ² → Prop), N ≤ S.card →
      NonCollinearFor 5 (S : Set ℝ²) → W ⊆ S → Z ⊆ S →
      η * S.card ≤ W.card →
      (∀ p ∈ W, η * S.card ≤ (Z.filter (R p)).card) →
      ∃ A ⊆ Z, A.card = 4 ∧ NonTrilinear (A : Set ℝ²) ∧
        ∃ U ⊆ W, δ * S.card ≤ U.card ∧ ∀ p ∈ U, ∀ a ∈ A, R p a

/-- A four-center inverse problem. The marked points give a partial matching
between four pencils, each of whose selected rays hits both companion colors.
Each marked point also has linearly many centers seeing both colors. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S U X Y Z : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      U ⊆ S → X ⊆ S → Y ⊆ S → Z ⊆ S →
      Disjoint U X → Disjoint U Y → Disjoint U Z →
      Disjoint X Y → Disjoint X Z → Disjoint Y Z →
      ε * S.card ≤ U.card →
      let sees := fun p r : ℝ² =>
        (∃ x ∈ X, x ∈ line[ℝ,p,r]) ∧ (∃ y ∈ Y, y ∈ line[ℝ,p,r])
      (∀ p ∈ U, ε * S.card ≤ (Z.filter (sees p)).card) →
      ∀ A ⊆ Z, A.card = 4 → NonTrilinear (A : Set ℝ²) →
        (∀ r ∈ A, Set.InjOn (fun p : ℝ² => line[ℝ,p,r]) (U : Set ℝ²) ∧
          ∀ p ∈ U, sees p r) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * S.card ≤ (U.filter (fun p => eval (fun i => p i) F = 0)).card

lemma exists_hit (X : Finset ℝ²) (L : AffineSubspace ℝ ℝ²)
    (h : (X.filter (fun p => p ∈ L)).card = 1) : ∃ x ∈ X, x ∈ L := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (X.filter (fun p => p ∈ L)).card by omega)
  exact ⟨x, Finset.mem_filter.mp hx⟩

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R2_H2_R1.H2 := by
  intro extract inverse _ η hη _
  obtain ⟨δ, hδ, N₁, frame⟩ := extract η hη
  let ε := min η δ
  obtain ⟨d, c, hc, N₂, capture⟩ := inverse ε (lt_min hη hδ)
  refine ⟨d, c, hc, max N₁ N₂, ?_⟩
  intro S W X Y Z hN hW hX hY hZ wX wY wZ xy xz yz h5 hsize _ _ _ _ B _ hits deg _ _ _ _
  let R := fun p r : ℝ² => line[ℝ,p,r] ∈ B
  have neighbors (p) (hp : p ∈ W) : η * S.card ≤ (Z.filter (R p)).card := by
    have cover : B.filter (fun L => p ∈ L) ⊆ (Z.filter (R p)).image (fun r => line[ℝ,p,r]) := by
      intro L hL
      obtain ⟨hLB, hpL⟩ := Finset.mem_filter.mp hL
      obtain ⟨r, hr, hrL⟩ := exists_hit Z L (hits L hLB).2.2.2.2
      have hpr : p ≠ r := fun e => Finset.disjoint_left.mp wZ hp (e.symm ▸ hr)
      obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := (hits L hLB).1
      have he := affineSpan_pair_eq_of_mem_of_mem_of_ne hpL hrL hpr
      exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨hr, by simpa only [R, he] using hLB⟩, he⟩
    have hw : p ∈ W ∪ X ∪ Y ∪ Z := by simp [hp]
    exact (deg p hw).trans (by exact_mod_cast (Finset.card_le_card cover).trans Finset.card_image_le)
  obtain ⟨A, hAZ, h4, hgen, U, hUW, hU, hcom⟩ :=
    frame S W Z R (by omega) h5 hW hZ hsize (by
      intro p hp
      rw [Finset.filter_congr_decidable Z (R p) (fun q => Classical.propDecidable (R p q))]
      exact neighbors p hp)
  let sees := fun p r : ℝ² =>
    (∃ x ∈ X, x ∈ line[ℝ,p,r]) ∧ (∃ y ∈ Y, y ∈ line[ℝ,p,r])
  have visible (p r) (h : R p r) : sees p r :=
    ⟨exists_hit X _ (hits _ h).2.2.1, exists_hit Y _ (hits _ h).2.2.2.1⟩
  have hSn : 0 ≤ (S.card : ℝ) := by positivity
  have many (p) (hp : p ∈ U) : ε * S.card ≤ (Z.filter (sees p)).card := by
    have hsub : Z.filter (R p) ⊆ Z.filter (sees p) :=
      Finset.monotone_filter_right Z (fun r _ => visible p r)
    exact (mul_le_mul_of_nonneg_right (min_le_left η δ) hSn).trans
      ((neighbors p (hUW hp)).trans (by exact_mod_cast Finset.card_le_card hsub))
  have injective (r) (hr : r ∈ A) :
      Set.InjOn (fun p : ℝ² => line[ℝ,p,r]) (U : Set ℝ²) := by
    intro p hp q hq he
    have hline := (hits _ (hcom p hp r hr)).2.1
    change line[ℝ,p,r] = line[ℝ,q,r] at he
    have hqL : q ∈ line[ℝ,p,r] := by rw [he]; exact left_mem_affineSpan_pair ..
    exact Finset.card_le_one.mp hline.le p (Finset.mem_filter.mpr ⟨hUW hp, left_mem_affineSpan_pair ..⟩)
      q (Finset.mem_filter.mpr ⟨hUW hq, hqL⟩)
  obtain ⟨F, hF, hd, hmany⟩ := capture S U X Y Z (by omega) h5
    (hUW.trans hW) hX hY hZ (wX.mono_left hUW) (wY.mono_left hUW) (wZ.mono_left hUW)
    xy xz yz ((mul_le_mul_of_nonneg_right (min_le_right η δ) hSn).trans hU)
    many A hAZ h4 hgen (fun r hr => ⟨injective r hr, fun p hp => visible p r (hcom p hp r hr)⟩)
  refine ⟨F, hF, hd, hmany.trans ?_⟩
  exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hUW)

end OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R2_H2_R1_H2_R1
