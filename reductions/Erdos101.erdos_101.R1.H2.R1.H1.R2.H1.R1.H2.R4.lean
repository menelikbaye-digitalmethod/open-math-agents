import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R1

-- Reduction Erdos101.erdos_101.R1.H2.R1.H1.R2.H1.R1.H2.R4
-- Credit: @Jwolf52

/-!
# Few degenerate pairs: uniqueness of the last vertex, and rarity of the third

* `H1` (uniqueness): once the pair `v` and the first coordinate `w` of a partner are fixed, only
  boundedly many second coordinates `w'` overlap with `v` in more than `M` places. No degree
  condition enters: on a cubic it says that the fourth side of a closing quadrilateral is determined.
* `H2` (rarity): for fixed `y ≠ w` only boundedly many `y'` admit a `w'` such that `(y, y')` and
  `(w, w')` overlap in more than `M` places. This is where degree at least four matters. The bound
  is uniform in the curve and no longer mentions `n`; `main` recovers the exceptional set by counting.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R1_H2_R4

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical

/-- The last vertex of a closing family of quadrilaterals is determined up to bounded choice. -/
def H1 : Prop :=
  let Q : Finset ℝ² → ℝ² × ℝ² → ℝ² × ℝ² → Prop := fun S u v =>
    ∃ z ∈ S, u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ z ≠ u.1 ∧ z ≠ v.1 ∧ z ≠ u.2 ∧ z ≠ v.2 ∧
      line[ℝ, u.1, v.1] ≠ line[ℝ, u.2, v.2] ∧
      z ∈ line[ℝ, u.1, v.1] ∧ z ∈ line[ℝ, u.2, v.2]
  ∀ d : ℕ, ∃ M : ℕ, ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) →
    ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
      (∀ p ∈ S, eval (fun i => p i) F = 0) →
      ∀ v ∈ (S ×ˢ S).filter (fun v => v.1 ≠ v.2), ∀ w ∈ S,
        (S.filter (fun w' => w ≠ w' ∧
          M < ((S ×ˢ S).filter (fun u => Q S u v ∧ Q S u (w, w'))).card)).card ≤ M

/-- For fixed `y ≠ w`, only boundedly many `y'` occur in closing families. -/
def H2 : Prop :=
  let Q : Finset ℝ² → ℝ² × ℝ² → ℝ² × ℝ² → Prop := fun S u v =>
    ∃ z ∈ S, u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ z ≠ u.1 ∧ z ≠ v.1 ∧ z ≠ u.2 ∧ z ≠ v.2 ∧
      line[ℝ, u.1, v.1] ≠ line[ℝ, u.2, v.2] ∧
      z ∈ line[ℝ, u.1, v.1] ∧ z ∈ line[ℝ, u.2, v.2]
  ∀ d : ℕ, ∃ M : ℕ, ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) →
    ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
      (∀ p ∈ S, eval (fun i => p i) F = 0) →
      ∀ y ∈ S, ∀ w ∈ S, y ≠ w →
        (S.filter (fun y' => ∃ w' ∈ S, w ≠ w' ∧
          M < ((S ×ˢ S).filter (fun u => Q S u (y, y') ∧ Q S u (w, w'))).card)).card ≤ M

/-- the counting step, for an abstract overlap count -/
lemma count {α : Type*} (S : Finset α) (n : ℕ) (hSn : S.card ≤ n) (η : ℝ) (hη : 0 < η) (f : α × α → α × α → ℕ)
    (M1 M2 M : ℕ) (hM1 : M1 ≤ M) (hM2 : M2 ≤ M) (hB : ((M2 : ℝ) + 1) / η ≤ M)
    (h1 : ∀ v ∈ S ×ˢ S, v.1 ≠ v.2 → ∀ w ∈ S, (S.filter fun w' => w ≠ w' ∧ M1 < f v (w, w')).card ≤ M1)
    (h2 : ∀ y ∈ S, ∀ w ∈ S, y ≠ w → (S.filter fun y' => ∃ w' ∈ S, w ≠ w' ∧ M2 < f (y, y') (w, w')).card ≤ M2) :
    ∃ Bad : Finset (α × α), Bad ⊆ (S ×ˢ S).filter (fun v => v.1 ≠ v.2) ∧ (Bad.card : ℝ) ≤ η * (n : ℝ) ^ 2 ∧
      ∀ v ∈ (S ×ˢ S).filter (fun v => v.1 ≠ v.2) \ Bad,
        (((S ×ˢ S).filter (fun v => v.1 ≠ v.2) \ Bad).filter fun v' => M < f v v').card ≤ M * M1 := by
  set W : α × α → Finset α := fun v => S.filter fun w => ∃ w' ∈ S, w ≠ w' ∧ M2 < f v (w, w')
  set Off := (S ×ˢ S).filter (fun v => v.1 ≠ v.2)
  refine ⟨Off.filter fun v => M < (W v).card, Finset.filter_subset _ _, ?_, fun v hv => ?_⟩
  · have hsum : ∑ v ∈ S ×ˢ S, (W v).card ≤ n ^ 2 * (M2 + 1) := by
      rw [Finset.sum_product]
      calc ∑ y ∈ S, ∑ y' ∈ S, (W (y, y')).card
          = ∑ y ∈ S, ∑ w ∈ S, (S.filter fun y' => ∃ w' ∈ S, w ≠ w' ∧ M2 < f (y, y') (w, w')).card := by
            refine Finset.sum_congr rfl fun y _ => ?_
            exact Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
              (fun y' w => ∃ w' ∈ S, w ≠ w' ∧ M2 < f (y, y') (w, w'))
        _ ≤ ∑ y ∈ S, (S.card * M2 + S.card) := by
            refine Finset.sum_le_sum fun y hy => ?_
            rw [← Finset.add_sum_erase S _ hy, add_comm]
            refine add_le_add ?_ (Finset.card_filter_le _ _)
            refine (Finset.sum_le_card_nsmul _ _ M2 fun w hw => ?_).trans ?_
            · exact h2 y hy w (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw).symm
            · rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ (Finset.card_erase_le)
        _ = S.card ^ 2 * (M2 + 1) := by rw [Finset.sum_const, smul_eq_mul]; ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hSn 2)
    have hb : (Off.filter fun v => M < (W v).card).card * M ≤ n ^ 2 * (M2 + 1) := by
      refine le_trans ?_ hsum
      rw [← smul_eq_mul]
      refine (Finset.card_nsmul_le_sum _ (fun v => (W v).card) _ fun v hv => (Finset.mem_filter.1 hv).2.le).trans ?_
      exact Finset.sum_le_sum_of_subset ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
    have hb' : ((Off.filter fun v => M < (W v).card).card : ℝ) * M ≤ (n : ℝ) ^ 2 * (M2 + 1) := by exact_mod_cast hb
    have hMp : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) hB
    rw [div_le_iff₀ hη] at hB
    refine le_of_mul_le_mul_right ?_ hMp
    calc _ ≤ (n : ℝ) ^ 2 * (M2 + 1) := hb'
      _ ≤ (n : ℝ) ^ 2 * (M * η) := by gcongr
      _ = _ := by ring
  · obtain ⟨hvO, hvB⟩ := Finset.mem_sdiff.1 hv
    have hvW : (W v).card ≤ M := by
      by_contra h; exact hvB (Finset.mem_filter.2 ⟨hvO, not_le.1 h⟩)
    obtain ⟨hvS, hvne⟩ := Finset.mem_filter.1 hvO
    refine (Finset.card_le_card (t := (W v).biUnion fun w => (S.filter fun w' => w ≠ w' ∧ M1 < f v (w, w')).image fun w' => (w, w')) ?_).trans ?_
    · rintro ⟨w, w'⟩ hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
      obtain ⟨hSS, hne⟩ := Finset.mem_filter.1 (Finset.mem_sdiff.1 hp1).1
      obtain ⟨hwS, hwS'⟩ := Finset.mem_product.1 hSS
      refine Finset.mem_biUnion.2 ⟨w, Finset.mem_filter.2 ⟨hwS, w', hwS', hne, lt_of_le_of_lt hM2 hp2⟩, ?_⟩
      exact Finset.mem_image.2 ⟨w', Finset.mem_filter.2 ⟨hwS', hne, lt_of_le_of_lt hM1 hp2⟩, rfl⟩
    · refine (Finset.card_biUnion_le_card_mul _ _ M1 fun w hw => ?_).trans (Nat.mul_le_mul_right _ hvW)
      exact Finset.card_image_le.trans (h1 v hvS hvne w (Finset.mem_filter.1 hw).1)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R1.H2 := by
  intro uniq rare d η hη
  obtain ⟨M1, h1⟩ := uniq d
  obtain ⟨M2, h2⟩ := rare d
  set M := max (max M1 M2) ⌈((M2 : ℝ) + 1) / η⌉₊
  refine ⟨max M (M * M1), 0, fun n _ S hSn hcol F hF h4 hd hS => ?_⟩
  obtain ⟨Bad, hB, hBc, hw⟩ := count S n hSn η hη
    (fun v v' => ((S ×ˢ S).filter (fun u =>
      (∃ z ∈ S, u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ z ≠ u.1 ∧ z ≠ v.1 ∧ z ≠ u.2 ∧ z ≠ v.2 ∧
        line[ℝ, u.1, v.1] ≠ line[ℝ, u.2, v.2] ∧ z ∈ line[ℝ, u.1, v.1] ∧ z ∈ line[ℝ, u.2, v.2]) ∧
      (∃ z ∈ S, u.1 ≠ v'.1 ∧ u.2 ≠ v'.2 ∧ z ≠ u.1 ∧ z ≠ v'.1 ∧ z ≠ u.2 ∧ z ≠ v'.2 ∧
        line[ℝ, u.1, v'.1] ≠ line[ℝ, u.2, v'.2] ∧ z ∈ line[ℝ, u.1, v'.1] ∧ z ∈ line[ℝ, u.2, v'.2]))).card)
    M1 M2 M ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _))
    ((Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _)))
    (fun v hv hne w hw => (le_of_eq (by congr!)).trans (h1 S hcol F hF h4 hd hS v (Finset.mem_filter.2 ⟨hv, hne⟩) w hw))
    (fun y hy w hw hne => (le_of_eq (by congr!)).trans (h2 S hcol F hF h4 hd hS y hy w hw hne))
  refine ⟨Bad, (by convert hB), hBc, fun v hv => ?_⟩
  refine le_trans ?_ (le_max_right _ _)
  refine le_trans (Finset.card_le_card ?_) (hw v (by convert hv))
  intro v' hv'
  obtain ⟨a, b⟩ := Finset.mem_filter.1 hv'
  refine Finset.mem_filter.2 ⟨by convert a, ?_⟩
  refine lt_of_le_of_lt (le_max_left M (M * M1)) (lt_of_lt_of_eq b (by congr!))

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R1_H2_R4
