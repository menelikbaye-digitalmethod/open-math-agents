import OMAReductions.R_Erdos101_erdos_101_R4_H2_R2

/-!
One color class supplies the first curve. Each later curve adds an uncovered
point to each surviving line until the product vanishes at all four points.
-/

-- Credit: @bennybuoy

namespace OMA.R_Erdos101_erdos_101_R4_H2_R2_H1_R1

open EuclideanGeometry MvPolynomial
open scoped Classical
open OMA.R_Erdos101_erdos_101_R4 (four_points)

/-- In the normalized configuration a bounded-degree curve captures a linear
number of points of the first non-anchor color. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ V V0 V1 V2 V3 W : Finset ℝ², N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) →
      V0 ⊆ V → V1 ⊆ V → V2 ⊆ V → V3 ⊆ V → W ⊆ V1 →
      Disjoint V0 V1 → Disjoint V0 V2 → Disjoint V0 V3 →
      Disjoint V1 V2 → Disjoint V1 V3 → Disjoint V2 V3 →
      (0 : ℝ²) ∈ V0 → EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ V0 →
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ V0 →
      η * (V.card : ℝ) ≤ V0.card → η * (V.card : ℝ) ≤ V1.card →
      η * (V.card : ℝ) ≤ V2.card → η * (V.card : ℝ) ≤ V3.card →
      (η ^ 4 / 2) * (V.card : ℝ) ≤ W.card →
      ∀ A : Finset (AffineSubspace ℝ ℝ²), η * (V.card : ℝ) ^ 2 ≤ A.card →
        (∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
          (V0.filter (fun p => p ∈ L)).card = 1 ∧
          (V1.filter (fun p => p ∈ L)).card = 1 ∧
          (V2.filter (fun p => p ∈ L)).card = 1 ∧
          (V3.filter (fun p => p ∈ L)).card = 1) →
        (∀ p ∈ V0 ∪ V1 ∪ V2 ∪ V3, η * (V.card : ℝ) ≤ (A.filter (fun L => p ∈ L)).card) →
        (∀ p ∈ W, p 0 ≠ 0 ∧ p 1 ≠ 0 ∧ p 0 + p 1 ≠ 1 ∧
          line[ℝ, (0 : ℝ²), p] ∈ A ∧
          line[ℝ, EuclideanSpace.single (0 : Fin 2) (1 : ℝ), p] ∈ A ∧
          line[ℝ, EuclideanSpace.single (1 : Fin 2) (1 : ℝ), p] ∈ A) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * (V.card : ℝ) ≤ (V1.filter (fun p => eval (fun i => p i) F = 0)).card

/-- Mark one incident point on each four-point line meeting a fixed curve at
an ambient point. A second curve captures the marks on a dense subfamily. -/
def H2 : Prop :=
  ∀ d : ℕ, ∀ δ : ℝ, 0 < δ → ∃ e : ℕ, ∃ b : ℝ, 0 < b ∧ ∃ N : ℕ,
    ∀ V : Finset ℝ², N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) →
    ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ d →
    ∀ B : Finset (AffineSubspace ℝ ℝ²), δ * (V.card : ℝ) ^ 2 ≤ B.card →
      (∀ L ∈ B, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
        ∃ p ∈ V, p ∈ L ∧ eval (fun i => p i) F = 0) →
      ∀ mark : AffineSubspace ℝ ℝ² → ℝ², (∀ L ∈ B, mark L ∈ V ∧ mark L ∈ L) →
        ∃ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 ∧ G.totalDegree ≤ e ∧
          b * (V.card : ℝ) ^ 2 ≤ (B.filter (fun L => eval (fun i => mark L i) G = 0)).card

/-- Grow the number of captured points on every surviving line by choosing
an uncovered mark whenever one exists. The bounds are uniform in the input. -/
lemma grow_capture (hmark : H2) (k d : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ D : ℕ, ∃ b : ℝ, 0 < b ∧ ∃ N : ℕ,
      ∀ V : Finset ℝ², N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) →
      ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ d →
      ∀ A : Finset (AffineSubspace ℝ ℝ²), δ * (V.card : ℝ) ^ 2 ≤ A.card →
        (∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
          ∃ p ∈ V, p ∈ L ∧ eval (fun i => p i) F = 0) →
        ∃ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 ∧ G.totalDegree ≤ D ∧
          ∃ B ⊆ A, b * (V.card : ℝ) ^ 2 ≤ B.card ∧ ∀ L ∈ B,
            min (k + 1) 4 ≤ (V.filter (fun p => p ∈ L ∧ eval (fun i => p i) G = 0)).card := by
  induction k with
  | zero =>
    refine ⟨d, δ, hδ, 0, ?_⟩
    intro V _ _ F hF hd A hA hlines
    refine ⟨F, hF, hd, A, Finset.Subset.refl _, hA, ?_⟩
    intro L hL
    obtain ⟨p, hp, hpL, hz⟩ := (hlines L hL).2
    exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hpL, hz⟩⟩
  | succ k ih =>
    obtain ⟨D, b, hb, N, hprev⟩ := ih
    obtain ⟨e, c, hc, M, hnext⟩ := hmark D b hb
    refine ⟨D + e, c, hc, max N M, ?_⟩
    intro V hn hnc F hF hd A hA hlines
    obtain ⟨P, hP, hD, B, hBA, hB, hcount⟩ :=
      hprev V ((le_max_left ..).trans hn) hnc F hF hd A hA hlines
    let pts (L : AffineSubspace ℝ ℝ²) := V.filter (fun p => p ∈ L)
    let zeros (L : AffineSubspace ℝ ℝ²) (Q : MvPolynomial (Fin 2) ℝ) :=
      V.filter (fun p => p ∈ L ∧ eval (fun i => p i) Q = 0)
    have hex (L) (hL : L ∈ B) : (zeros L P).Nonempty :=
      Finset.card_pos.mp (lt_of_lt_of_le (by omega : 0 < min (k + 1) 4) (hcount L hL))
    have hmarked (L) (hL : L ∈ B) : ∃ p ∈ pts L,
        p ∈ zeros L P → pts L ⊆ zeros L P := by
      by_cases hsub : pts L ⊆ zeros L P
      · obtain ⟨p, hp⟩ := hex L hL
        obtain ⟨hv, hl, _⟩ := Finset.mem_filter.mp hp
        exact ⟨p, Finset.mem_filter.mpr ⟨hv, hl⟩, fun _ => hsub⟩
      · obtain ⟨p, hp, hout⟩ := Finset.not_subset.mp hsub
        exact ⟨p, hp, fun h => (hout h).elim⟩
    let mark (L) : ℝ² := if hL : L ∈ B then (hmarked L hL).choose else 0
    have hm (L) (hL : L ∈ B) : mark L ∈ pts L ∧
        (mark L ∈ zeros L P → pts L ⊆ zeros L P) := by
      simpa only [mark, dif_pos hL] using (hmarked L hL).choose_spec
    have hseed (L) (hL : L ∈ B) : L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
        ∃ p ∈ V, p ∈ L ∧ eval (fun i => p i) P = 0 := by
      obtain ⟨p, hp⟩ := hex L hL
      exact ⟨(hlines L (hBA hL)).1, p, Finset.mem_filter.mp hp⟩
    obtain ⟨Q, hQ, he, hsurvive⟩ :=
      hnext V ((le_max_right ..).trans hn) hnc P hP hD B hB hseed mark
        (fun L hL => Finset.mem_filter.mp (hm L hL).1)
    refine ⟨P * Q, mul_ne_zero hP hQ, (totalDegree_mul ..).trans (Nat.add_le_add hD he),
      B.filter (fun L => eval (fun i => mark L i) Q = 0),
      (Finset.filter_subset ..).trans hBA, hsurvive, ?_⟩
    intro L hL
    obtain ⟨hLB, hz⟩ := Finset.mem_filter.mp hL
    have hinc : zeros L P ⊆ zeros L (P * Q) := by
      intro p hp
      obtain ⟨hv, hl, hzP⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hv, hl, by simp [map_mul, hzP]⟩
    have hpt := hm L hLB
    by_cases hp : mark L ∈ zeros L P
    · have hall := Finset.card_le_card ((hpt.2 hp).trans hinc)
      have hfour : (pts L).card = 4 := four_points (hseed L hLB).1
      exact (min_le_right _ _).trans (hfour ▸ hall)
    · have hptmem := Finset.mem_filter.mp hpt.1
      have hnew : mark L ∈ zeros L (P * Q) :=
        Finset.mem_filter.mpr ⟨hptmem.1, hptmem.2, by simp [map_mul, hz]⟩
      have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨hinc, fun eq => hp (eq ▸ hnew)⟩)
      have hold : min (k + 1) 4 ≤ (zeros L P).card := hcount L hLB
      change min (k + 1 + 1) 4 ≤ (zeros L (P * Q)).card
      omega

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R4_H2_R2.H1 := by
  intro hcolor hmark η hη
  obtain ⟨d, a, ha, N, hfirst⟩ := hcolor η hη
  obtain ⟨D, b, hb, M, hfinish⟩ := grow_capture hmark 3 d (a * η) (mul_pos ha hη)
  refine ⟨D, b, hb, max N M, ?_⟩
  intro V V0 V1 V2 V3 W hn hnc h0 h1 h2 h3 hW
    h01 h02 h03 h12 h13 h23 he0 he1 he2 hs0 hs1 hs2 hs3 hsW A hA hlines hdeg hfocal
  obtain ⟨F, hF, hd, hmass⟩ := hfirst V V0 V1 V2 V3 W ((le_max_left ..).trans hn) hnc
    h0 h1 h2 h3 hW h01 h02 h03 h12 h13 h23 he0 he1 he2 hs0 hs1 hs2 hs3 hsW
    A hA hlines hdeg hfocal
  let T := V1.filter (fun p => eval (fun i => p i) F = 0)
  let B := A.filter (fun L => ∃ p ∈ T, p ∈ L)
  have hBsub : B ⊆ A := Finset.filter_subset ..
  have hBseed (L) (hL : L ∈ B) : L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
      ∃ p ∈ V, p ∈ L ∧ eval (fun i => p i) F = 0 := by
    obtain ⟨hLA, p, hp, hpL⟩ := Finset.mem_filter.mp hL
    obtain ⟨hV1, hz⟩ := Finset.mem_filter.mp hp
    exact ⟨(hlines L hLA).1, p, h1 hV1, hpL, hz⟩
  have count : (∑ p ∈ T, (A.filter (fun L => p ∈ L)).card) = B.card := by
    have swap : (∑ L ∈ A, (T.filter (fun p => p ∈ L)).card) =
        ∑ p ∈ T, (A.filter (fun L => p ∈ L)).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun L p => p ∈ L)
    rw [← swap]
    have per (L) (hL : L ∈ A) : (T.filter (fun p => p ∈ L)).card =
        if ∃ p ∈ T, p ∈ L then 1 else 0 := by
      split_ifs with h
      · obtain ⟨p, hp, hpL⟩ := h
        have hpos : 0 < (T.filter (fun p => p ∈ L)).card := Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hpL⟩⟩
        have hle := Finset.card_le_card (Finset.filter_subset_filter (fun p => p ∈ L)
          (show T ⊆ V1 from Finset.filter_subset ..))
        rw [(hlines L hL).2.2.1] at hle
        omega
      · apply Finset.card_eq_zero.mpr
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hp
        exact h ⟨p, Finset.mem_filter.mp hp⟩
    rw [Finset.sum_congr rfl per, Finset.sum_boole]
    rfl
  have hBdense : (a * η) * (V.card : ℝ) ^ 2 ≤ B.card := by
    calc
      _ = (a * V.card) * (η * V.card) := by ring
      _ ≤ (T.card : ℝ) * (η * V.card) := mul_le_mul_of_nonneg_right hmass (by positivity)
      _ = ∑ _p ∈ T, η * (V.card : ℝ) := by simp
      _ ≤ ∑ p ∈ T, ((A.filter (fun L => p ∈ L)).card : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        have hp1 : p ∈ V1 := (Finset.mem_filter.mp hp).1
        exact hdeg p (by simp [hp1])
      _ = _ := by exact_mod_cast count
  obtain ⟨G, hG, hD, C, hCB, hc, hfour⟩ :=
    hfinish V ((le_max_right ..).trans hn) hnc F hF hd B hBdense hBseed
  refine ⟨G, hG, hD, hc.trans (Nat.cast_le.mpr (Finset.card_le_card ?_))⟩
  intro L hL
  refine Finset.mem_filter.mpr ⟨hBsub (hCB hL), ?_⟩
  have hsub : (V.filter (fun p => p ∈ L ∧ eval (fun i => p i) G = 0)) ⊆
      V.filter (fun p => p ∈ L) := by
    intro p hp
    obtain ⟨hv, hl, _⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hv, hl⟩
  have heq := Finset.eq_of_subset_of_card_le hsub
    ((four_points (hBseed L (hCB hL)).1).le.trans (hfour L hL))
  intro p hp hpL
  exact (Finset.mem_filter.mp (heq.symm ▸ Finset.mem_filter.mpr ⟨hp, hpL⟩)).2.2

end OMA.R_Erdos101_erdos_101_R4_H2_R2_H1_R1
