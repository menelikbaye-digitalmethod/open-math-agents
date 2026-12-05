import OMAReductions.R_Erdos101_erdos_101_R5_H2_R3

/-!
A violation of the focal sparsity bound gives at least δ² |V|² / 4
distinct four-point lines meeting W and avoiding the foci. Ordered extraction
puts the four incidences in separate projection intervals. Each surviving line
is then determined by its two endpoints in the outer intervals.
-/

namespace OMA.R_Erdos101_erdos_101_R5_H2_R3_H2_R1

open EuclideanGeometry
open scoped Classical Finset

/-- Ordered extraction for marked four-point lines. Sort the points by a generic
projection and divide the order into blocks of roughly equal size. Lines with
two points in a common block can be charged to distinct within-block pairs.
Among the remaining lines, pigeonhole the four block indices and the position
of a marked point. In that block retain only marked points. -/
def H1 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ V W : Finset ℝ², N ≤ V.card → W ⊆ V →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
      ρ * (V.card : ℝ) ^ 2 ≤ A.card →
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧ ∃ p ∈ W, p ∈ L) →
      ∃ (f : ℝ² →ₗ[ℝ] ℝ) (S : Fin 4 → Finset ℝ²) (j : Fin 4),
        (∀ i, S i ⊆ V) ∧ S j ⊆ W ∧
        (∀ i k, i < k → ∀ x ∈ S i, ∀ y ∈ S k, f x < f y) ∧
        ∃ B ⊆ A, η * (V.card : ℝ) ^ 2 ≤ B.card ∧
          ∀ L ∈ B, ∀ i, ∃ x ∈ S i, x ∈ L

/-- In the ordered case, count endpoint pairs whose secant meets both middle
sets and avoids the four foci. Only the designated part needs focal data. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ,
    ∀ V : Finset ℝ², N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) →
    ∀ q : Fin 4 → ℝ², q 0 = !₂[0, 0] → q 1 = !₂[1, 0] → q 2 = !₂[0, 1] →
      (q 3) 0 ≠ 0 → (q 3) 1 ≠ 0 → (q 3) 0 + (q 3) 1 ≠ 1 →
      (∀ i, q i ∈ V) →
      (∀ i j k, i ≠ j → j ≠ k → i ≠ k → ¬ Collinear ℝ ({q i, q j, q k} : Set ℝ²)) →
    ∀ (f : ℝ² →ₗ[ℝ] ℝ) (S : Fin 4 → Finset ℝ²) (j : Fin 4),
      (∀ i, S i ⊆ V) →
      (∀ i k, i < k → ∀ x ∈ S i, ∀ y ∈ S k, f x < f y) →
      (∀ p ∈ S j, (∀ a b, a ≠ b → p ∉ line[ℝ, q a, q b]) ∧
        ∀ a, line[ℝ, q a, p] ∈ linesWithPointsFor 4 (V : Set ℝ²)) →
      (∀ a, Set.InjOn (fun p : ℝ² => line[ℝ, q a, p]) (S j : Set ℝ²)) →
      ((((S 0) ×ˢ (S 3)).filter (fun e =>
        (∃ x ∈ S 1, x ∈ line[ℝ, e.1, e.2]) ∧
        (∃ y ∈ S 2, y ∈ line[ℝ, e.1, e.2]) ∧
        ∀ a, q a ∉ line[ℝ, e.1, e.2])).card : ℝ) < η * (V.card : ℝ) ^ 2

lemma marked_line_count {V W : Finset ℝ²} {δ : ℝ} (hWV : W ⊆ V)
    {A : Finset (AffineSubspace ℝ ℝ²)}
    (hfour : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²))
    (hdeg : ∀ p ∈ W, δ * (V.card : ℝ) ≤ (A.filter (fun L => p ∈ L)).card) :
    W.card * (δ * (V.card : ℝ)) ≤ 4 * (A.card : ℝ) := by
  classical
  have hsum : (∑ p ∈ W, (A.filter (fun L => p ∈ L)).card) =
      ∑ L ∈ A, (W.filter (fun p => p ∈ L)).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun p L => p ∈ L)
  have hcap : (∑ L ∈ A, (W.filter (fun p => p ∈ L)).card) ≤ ∑ _L ∈ A, 4 := by
    apply Finset.sum_le_sum
    intro L hL
    exact (Finset.card_le_card (Finset.filter_subset_filter _ hWV)).trans_eq
      (R_Erdos101_erdos_101_R5.four_points (hfour L hL))
  calc
    _ = ∑ _p ∈ W, δ * (V.card : ℝ) := by simp
    _ ≤ ∑ p ∈ W, ((A.filter (fun L => p ∈ L)).card : ℝ) := Finset.sum_le_sum hdeg
    _ ≤ 4 * (A.card : ℝ) := by
      have h := hsum.le.trans hcap
      simp only [Finset.sum_const, smul_eq_mul] at h
      rw [mul_comm]
      exact_mod_cast h

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R5_H2_R3.H2 := by
  classical
  intro extract sparse δ hδ
  obtain ⟨η, hη, N, hN⟩ := extract (δ ^ 2 / 4) (by positivity)
  obtain ⟨M, hM⟩ := sparse η hη
  refine ⟨max N M, ?_⟩
  intro V W hn hWV hnc q h0 h1 h2 hx hy hxy hq htri hweb _ hcard hdeg
  by_contra! hlarge
  let A := (R_Erdos101_erdos_101_R5.four_lines_finite V).toFinset.filter
    (fun L => (∃ p ∈ W, p ∈ L) ∧ ∀ i, q i ∉ L)
  have memA (L) : L ∈ A ↔ L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
      (∃ p ∈ W, p ∈ L) ∧ ∀ i, q i ∉ L := by simp [A]
  have hcount := marked_line_count (δ := δ) (A := A) hWV
    (fun L hL => ((memA L).mp hL).1) (by
      intro p hp
      obtain ⟨P, hP, hlines⟩ := hdeg p hp
      apply hP.trans
      exact_mod_cast Finset.card_le_card (show P ⊆ A.filter (fun L => p ∈ L) from by
        intro L hL
        obtain ⟨hpL, hfour, havoid⟩ := hlines L hL
        exact Finset.mem_filter.mpr ⟨(memA L).mpr ⟨hfour, ⟨p, hp, hpL⟩, havoid⟩, hpL⟩))
  have hdense : δ ^ 2 / 4 * (V.card : ℝ) ^ 2 ≤ A.card := by
    have h := mul_le_mul_of_nonneg_right hlarge (show 0 ≤ δ * (V.card : ℝ) by positivity)
    linarith
  obtain ⟨f, S, j, hSV, hSW, hord, B, hBA, hB, hhit⟩ :=
    hN V W ((le_max_left ..).trans hn) hWV A hdense
      (fun L hL => ⟨((memA L).mp hL).1, ((memA L).mp hL).2.1⟩)
  have hupper := hM V ((le_max_right ..).trans hn) hnc q h0 h1 h2 hx hy hxy hq htri
    f S j hSV hord (fun p hp => (hweb p (hSW hp)).2.2.2)
    (fun a => (Finset.card_image_iff.mp (hcard a)).mono (Finset.coe_subset.mpr hSW))
  let E := ((S 0) ×ˢ (S 3)).filter (fun e =>
    (∃ x ∈ S 1, x ∈ line[ℝ, e.1, e.2]) ∧ (∃ y ∈ S 2, y ∈ line[ℝ, e.1, e.2]) ∧
    ∀ a, q a ∉ line[ℝ, e.1, e.2])
  have hcover : B ⊆ E.image (fun e => line[ℝ, e.1, e.2]) := by
    intro L hL
    obtain ⟨x, hxS, hxL⟩ := hhit L hL 0
    obtain ⟨y, hyS, hyL⟩ := hhit L hL 3
    have hne : x ≠ y := fun he => (hord 0 3 (by decide) x hxS y hyS).ne (congrArg f he)
    obtain ⟨hfour, _, havoid⟩ := (memA L).mp (hBA hL)
    have heq := R_Erdos101_erdos_101_R5.line_through hfour hxL hyL hne
    apply Finset.mem_image.mpr
    refine ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxS, hyS⟩, ?_⟩, heq⟩
    change (∃ a ∈ S 1, a ∈ line[ℝ, x, y]) ∧ (∃ b ∈ S 2, b ∈ line[ℝ, x, y]) ∧ _
    rw [heq]
    exact ⟨hhit L hL 1, hhit L hL 2, havoid⟩
  have hle : (B.card : ℝ) ≤ E.card := by
    exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_image_le
  exact (hB.trans hle).not_gt hupper

end OMA.R_Erdos101_erdos_101_R5_H2_R3_H2_R1
