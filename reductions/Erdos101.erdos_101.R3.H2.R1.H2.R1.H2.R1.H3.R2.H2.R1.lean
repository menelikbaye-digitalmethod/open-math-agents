import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R1_H3_R2

/-!
# Slope Elimination, Steiner Ceiling Closure, and Minimum-Degree Core for `Erdos101.erdos_101.R3.H2.R1.H2.R1.H2.R1.H3.R2.H2`

We decompose `OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R1_H3_R2.H2` into four distinct steps:
1. `H1`: Parallel-pencil four-point line bounds for slopes `1` and `-1`.
2. `H2`: Steiner pair-packing bound (`12 * |G| ≤ |V| * (|V| - 1)`), closing `ε ≥ 1 / 12`.
3. `H3`: Iterative low-degree peeling extracting a linear-minimum-degree four-point-line core `(V', G')`.
4. `H4`: Residual sparsity on a linear-minimum-degree, non-slope-`(1, -1)` rainbow core (`0 < ε < 1 / 12`).
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R1_H3_R2_H2_R1

open EuclideanGeometry Finset
open scoped EuclideanGeometry Classical

/-- Parallel-pencil four-point line bounds for slopes `1` and `-1`. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    4 * (A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - (1 : ℝ) * p 0 = q 1 - (1 : ℝ) * q 0)).card ≤ S.card ∧
    4 * (A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - (-1 : ℝ) * p 0 = q 1 - (-1 : ℝ) * q 0)).card ≤ S.card

/-- Steiner pair-packing bound for four-point lines. -/
def H2 : Prop :=
  ∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    12 * A.card ≤ S.card * (S.card - 1)

/-- Iterative low-degree peeling extracting a linear-minimum-degree four-point-line core. -/
def H3 : Prop :=
  ∀ (c : ℝ), 0 < c → ∀ (V : Finset ℝ²) (G : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ G, L ∈ linesWithPointsFor 4 (V : Set ℝ²)) →
    ∃ (V' : Finset ℝ²) (G' : Finset (AffineSubspace ℝ ℝ²)),
      V' ⊆ V ∧ G' ⊆ G ∧
      (G.card : ℝ) - (G'.card : ℝ) ≤ c * (V.card : ℝ) ^ 2 ∧
      (∀ L ∈ G', L ∈ linesWithPointsFor 4 (V' : Set ℝ²)) ∧
      (∀ p ∈ V', c * (V.card : ℝ) ≤ ((G'.filter (fun L => p ∈ L)).card : ℝ))

/-- Residual sparsity on a linear-minimum-degree non-slope-`(1, -1)` rainbow core (`0 < ε < 1 / 12`). -/
def H4 : Prop :=
  ∀ K : ℕ, ∀ ε : ℝ, 0 < ε → ε < 1 / 12 → ∃ N : ℕ,
    ∀ V B : Finset ℝ², N ≤ V.card → Disjoint V B →
    NonCollinearFor 5 ((V ∪ B : Finset ℝ²) : Set ℝ²) → B.card ^ 2 ≤ K * V.card →
    ∀ (χ : ℝ² → Fin 4 × Fin 4) (U : Fin 4 → Finset ℝ²),
    (∀ i, U i ⊆ V) → (∀ i j, i ≠ j → Disjoint (U i) (U j)) →
    (∀ i, ∀ p ∈ U i, ∃ w : Fin 4 → ℝ²,
      (∀ j, w j ∈ B ∧ χ (w j) = (i, j)) ∧
      line[ℝ, w 0, w 1] ≠ line[ℝ, w 2, w 3] ∧ p ∈ line[ℝ, w 0, w 1] ∧ p ∈ line[ℝ, w 2, w 3]) →
    ∀ (V' : Finset ℝ²) (G' : Finset (AffineSubspace ℝ ℝ²)),
    V' ⊆ V →
    (∀ L ∈ G', L ∈ linesWithPointsFor 4 (V' : Set ℝ²) ∧ (∀ i, ∃ p ∈ U i ∩ V', p ∈ L) ∧
      ∀ p ∈ V', ∀ q ∈ V', p ∈ L → q ∈ L → p ≠ q →
        p 0 ≠ q 0 ∧ p 1 ≠ q 1 ∧
        p 1 - (1 : ℝ) * p 0 ≠ q 1 - (1 : ℝ) * q 0 ∧
        p 1 - (-1 : ℝ) * p 0 ≠ q 1 - (-1 : ℝ) * q 0) →
    (∀ p ∈ V', (ε / 4) * (V.card : ℝ) ≤ ((G'.filter (fun L => p ∈ L)).card : ℝ)) →
    (G'.card : ℝ) < (ε / 4) * (V.card : ℝ) ^ 2

lemma four_point_subset_eq {V' V : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hV'V : V' ⊆ V)
    (hL' : L ∈ linesWithPointsFor 4 (V' : Set ℝ²))
    (hL : L ∈ linesWithPointsFor 4 (V : Set ℝ²)) :
    (↑L : Set ℝ²) ∩ (V' : Set ℝ²) = (↑L : Set ℝ²) ∩ (V : Set ℝ²) := by
  have hsub : (↑L : Set ℝ²) ∩ (V' : Set ℝ²) ⊆ (↑L : Set ℝ²) ∩ (V : Set ℝ²) :=
    Set.inter_subset_inter_right _ (Finset.coe_subset.mpr hV'V)
  have hfin : ((↑L : Set ℝ²) ∩ (V : Set ℝ²)).Finite :=
    Set.Finite.inter_of_right (Finset.finite_toSet V) _
  exact Set.eq_of_subset_of_ncard_le hsub (by rw [hL'.2, hL.2]) hfin

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R1_H3_R2.H2 := by
  intro h1 h2 h3 h4 K ε hε
  by_cases hε12 : ε < 1 / 12
  · obtain ⟨N₄, hN₄⟩ := h4 K ε hε hε12
    let N₁ := Nat.ceil (1 / ε) + 1
    refine ⟨max N₄ N₁, ?_⟩
    intro V B hVN hdisj hnc _hmel hBK χ U hUV hUdisj hgen G hG
    by_contra hnot
    push Not at hnot
    have hVN4 : N₄ ≤ V.card := le_trans (le_max_left _ _) hVN
    have hVN1 : N₁ ≤ V.card := le_trans (le_max_right _ _) hVN
    have hVpos : (0 : ℝ) < (V.card : ℝ) := by
      have : 1 ≤ V.card := le_trans (Nat.le_add_left 1 _) hVN1
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one this
    have hV_ge : 1 / ε ≤ (V.card : ℝ) := by
      have hceil : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil _
      have hle : (Nat.ceil (1 / ε) : ℝ) ≤ (V.card : ℝ) := by
        exact_mod_cast le_trans (Nat.le_succ _) hVN1
      exact le_trans hceil hle
    have hG4 : ∀ L ∈ G, L ∈ linesWithPointsFor 4 (V : Set ℝ²) := fun L hL => (hG L hL).1
    let Gs1 := G.filter (fun L => ∃ p ∈ V, ∃ q ∈ V, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - (1 : ℝ) * p 0 = q 1 - (1 : ℝ) * q 0)
    let Gs2 := G.filter (fun L => ∃ p ∈ V, ∃ q ∈ V, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - (-1 : ℝ) * p 0 = q 1 - (-1 : ℝ) * q 0)
    let G₀ := G.filter (fun L => ∀ p ∈ V, ∀ q ∈ V, p ∈ L → q ∈ L → p ≠ q →
      p 1 - (1 : ℝ) * p 0 ≠ q 1 - (1 : ℝ) * q 0 ∧ p 1 - (-1 : ℝ) * p 0 ≠ q 1 - (-1 : ℝ) * q 0)
    have hcov : G ⊆ G₀ ∪ (Gs1 ∪ Gs2) := by
      intro L hL
      by_cases hq1 : ∃ p ∈ V, ∃ q ∈ V, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - (1 : ℝ) * p 0 = q 1 - (1 : ℝ) * q 0
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, hq1⟩))
      · by_cases hq2 : ∃ p ∈ V, ∃ q ∈ V, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - (-1 : ℝ) * p 0 = q 1 - (-1 : ℝ) * q 0
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, hq2⟩))
        · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, ?_⟩)
          intro p hp q hq hpL hqL hpq
          exact ⟨fun h => hq1 ⟨p, hp, q, hq, hpL, hqL, hpq, h⟩,
                 fun h => hq2 ⟨p, hp, q, hq, hpL, hqL, hpq, h⟩⟩
    have hcard_le : G.card ≤ G₀.card + Gs1.card + Gs2.card := by
      have h1u := Finset.card_le_card hcov
      have h2u := Finset.card_union_le G₀ (Gs1 ∪ Gs2)
      have h3u := Finset.card_union_le Gs1 Gs2
      omega
    obtain ⟨hGs1, hGs2⟩ := h1 V G hG4
    have hGs1_r : (Gs1.card : ℝ) ≤ (V.card : ℝ) / 4 := by
      have hcast : ((4 * Gs1.card : ℕ) : ℝ) ≤ (V.card : ℝ) := Nat.cast_le.mpr hGs1
      push_cast at hcast
      linarith
    have hGs2_r : (Gs2.card : ℝ) ≤ (V.card : ℝ) / 4 := by
      have hcast : ((4 * Gs2.card : ℕ) : ℝ) ≤ (V.card : ℝ) := Nat.cast_le.mpr hGs2
      push_cast at hcast
      linarith
    have h1le : (1 : ℝ) ≤ ε * (V.card : ℝ) := by
      have := (div_le_iff₀ hε).mp hV_ge; linarith
    have hVhalf : (V.card : ℝ) / 2 ≤ (ε / 2) * (V.card : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right h1le (le_of_lt hVpos); linarith
    have hG0_lb : (ε / 2) * (V.card : ℝ) ^ 2 ≤ (G₀.card : ℝ) := by
      have hcr : (G.card : ℝ) ≤ (G₀.card : ℝ) + (Gs1.card : ℝ) + (Gs2.card : ℝ) := by exact_mod_cast hcard_le
      linarith
    have hG04 : ∀ L ∈ G₀, L ∈ linesWithPointsFor 4 (V : Set ℝ²) :=
      fun L hL => hG4 L (Finset.mem_filter.mp hL).1
    obtain ⟨V', G', hV'V, hG'G0, hloss, hG'4, hdeg⟩ := h3 (ε / 4) (by linarith) V G₀ hG04
    have hG'_lb : (ε / 4) * (V.card : ℝ) ^ 2 ≤ (G'.card : ℝ) := by linarith
    have hG'_lt : (G'.card : ℝ) < (ε / 4) * (V.card : ℝ) ^ 2 := by
      refine hN₄ V B hVN4 hdisj hnc hBK χ U hUV hUdisj hgen V' G' hV'V ?_ hdeg
      intro L hL
      obtain ⟨hLG, hnd⟩ := Finset.mem_filter.mp (hG'G0 hL)
      obtain ⟨hL4V, hUi, hax⟩ := hG L hLG
      have heqV := four_point_subset_eq hV'V (hG'4 L hL) hL4V
      refine ⟨hG'4 L hL, fun i => ?_, fun p hp q hq hpL hqL hpq =>
        ⟨(hax p (hV'V hp) q (hV'V hq) hpL hqL hpq).1, (hax p (hV'V hp) q (hV'V hq) hpL hqL hpq).2,
         (hnd p (hV'V hp) q (hV'V hq) hpL hqL hpq).1, (hnd p (hV'V hp) q (hV'V hq) hpL hqL hpq).2⟩⟩
      obtain ⟨p, hpUi, hpL⟩ := hUi i
      have hpV : p ∈ (↑L : Set ℝ²) ∩ (V : Set ℝ²) := ⟨hpL, Finset.mem_coe.mpr (hUV i hpUi)⟩
      rw [← heqV] at hpV
      exact ⟨p, Finset.mem_inter.mpr ⟨hpUi, Finset.mem_coe.mp hpV.2⟩, hpL⟩
    linarith
  · refine ⟨1, ?_⟩
    intro V B hV1 _ _ _hmel _ _ _ _ _ _ G hG
    have hSt := h2 V G (fun L hL => (hG L hL).1)
    have hlt_nat : V.card * (V.card - 1) < V.card * V.card :=
      Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (by omega) Nat.zero_lt_one) (by omega)
    have hlt_r : (12 : ℝ) * (G.card : ℝ) < (V.card : ℝ) ^ 2 := by
      have h : ((12 * G.card : ℕ) : ℝ) < ((V.card * V.card : ℕ) : ℝ) := by
        exact_mod_cast lt_of_le_of_lt hSt hlt_nat
      push_cast at h; nlinarith
    have hge12 : (1 : ℝ) / 12 ≤ ε := not_lt.mp hε12
    have hVsq : (0 : ℝ) < (V.card : ℝ) ^ 2 := by
      have : (0 : ℝ) < (V.card : ℝ) := by exact_mod_cast (show 0 < V.card by omega)
      positivity
    nlinarith

end OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R1_H3_R2_H2_R1
