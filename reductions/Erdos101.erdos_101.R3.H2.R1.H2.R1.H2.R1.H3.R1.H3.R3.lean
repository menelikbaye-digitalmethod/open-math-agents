import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R1_H3_R1

/-!
# Slope Elimination, Rainbow Secant Projection, and Cauchy-Schwarz Core for `Erdos101.erdos_101.R3.H2.R1.H2.R1.H2.R1.H3.R1.H3`

We decompose `OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R1_H3_R1.H3` into four distinct steps:
1. `H1`: Parallel-pencil four-point line bounds for slopes `3` and `-3`.
2. `H2`: Injective rainbow secant projection from four-point lines meeting `U 0, U 1` into `U 0 ×ˢ U 1`.
3. `H3`: Dense bipartite Cauchy-Schwarz common-neighbor extraction.
4. `H4`: Subquadratic common-neighbor multiplicity for non-slope-`(3, -3)` rainbow secants.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R1_H3_R1_H3_R3

open EuclideanGeometry Finset
open scoped EuclideanGeometry Classical

/-- Parallel-pencil four-point line bounds for slopes `3` and `-3`. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    4 * (A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - (3 : ℝ) * p 0 = q 1 - (3 : ℝ) * q 0)).card ≤ S.card ∧
    4 * (A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - (-3 : ℝ) * p 0 = q 1 - (-3 : ℝ) * q 0)).card ≤ S.card

/-- Injection from rainbow four-point lines into secant pairs of `X ×ˢ Y`. -/
def H2 : Prop :=
  ∀ (V X Y : Finset ℝ²) (G : Finset (AffineSubspace ℝ ℝ²)),
    Disjoint X Y →
    (∀ L ∈ G, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧ (∃ x ∈ X, x ∈ L) ∧ (∃ y ∈ Y, y ∈ L)) →
    G.card ≤ ((X ×ˢ Y).filter (fun z => line[ℝ, z.1, z.2] ∈ G)).card

/-- Cauchy-Schwarz common-neighbor extraction on a dense bipartite graph `E ⊆ X ×ˢ Y`. -/
def H3 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ κ : ℝ, 0 < κ ∧ ∃ N : ℕ,
    ∀ (n : ℕ) (X Y : Finset ℝ²) (E : Finset (ℝ² × ℝ²)),
      N ≤ n → X.card ≤ n → Y.card ≤ n → E ⊆ X ×ˢ Y →
      η * (n : ℝ) ^ 2 ≤ (E.card : ℝ) →
      κ * (n : ℝ) ^ 2 ≤ (((X ×ˢ X).filter (fun c => c.1 ≠ c.2 ∧
        κ * (n : ℝ) ≤ ((Y.filter (fun t => (c.1, t) ∈ E ∧ (c.2, t) ∈ E)).card : ℝ))).card : ℝ)

/-- Subquadratic common-neighbor multiplicity for non-slope-`(3, -3)` rainbow secants. -/
def H4 : Prop :=
  ∀ K : ℕ, ∀ κ : ℝ, 0 < κ → ∃ N : ℕ,
    ∀ V B : Finset ℝ², N ≤ V.card → Disjoint V B →
    NonCollinearFor 5 ((V ∪ B : Finset ℝ²) : Set ℝ²) → B.card ^ 2 ≤ K * V.card →
    ∀ (χ : ℝ² → Fin 4 × Fin 4) (U : Fin 4 → Finset ℝ²),
    (∀ i, U i ⊆ V) → (∀ i j, i ≠ j → Disjoint (U i) (U j)) →
    (∀ i, ∀ p ∈ U i, ∃ w : Fin 4 → ℝ²,
      (∀ j, w j ∈ B ∧ χ (w j) = (i, j)) ∧
      line[ℝ, w 0, w 1] ≠ line[ℝ, w 2, w 3] ∧ p ∈ line[ℝ, w 0, w 1] ∧ p ∈ line[ℝ, w 2, w 3]) →
    let E := (U 0 ×ˢ U 1).filter (fun z =>
      let L := line[ℝ, z.1, z.2]
      L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧ (∀ i, ∃ p ∈ U i, p ∈ L) ∧
      ∀ p ∈ V, ∀ q ∈ V, p ∈ L → q ∈ L → p ≠ q →
        p 0 ≠ q 0 ∧ p 1 ≠ q 1 ∧
        p 1 - (3 : ℝ) * p 0 ≠ q 1 - (3 : ℝ) * q 0 ∧
        p 1 - (-3 : ℝ) * p 0 ≠ q 1 - (-3 : ℝ) * q 0)
    (((U 0 ×ˢ U 0).filter (fun c => c.1 ≠ c.2 ∧
      κ * (V.card : ℝ) ≤ (((U 1).filter (fun t => (c.1, t) ∈ E ∧ (c.2, t) ∈ E)).card : ℝ))).card : ℝ)
      < κ * (V.card : ℝ) ^ 2

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4 _hvert _hhoriz K ε hε
  obtain ⟨κ, hκ, N₃, hN₃⟩ := h3 (ε / 2) (by linarith)
  obtain ⟨N₄, hN₄⟩ := h4 K κ hκ
  let N₁ := Nat.ceil (1 / ε) + 1
  refine ⟨max N₁ (max N₃ N₄), ?_⟩
  intro V B hVN hdisj hnc hBK χ U hUV hUdisj hgen G hG
  by_contra hnot
  push Not at hnot
  have hVN1 : N₁ ≤ V.card := le_trans (le_max_left _ _) hVN
  have hVN3 : N₃ ≤ V.card := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hVN
  have hVN4 : N₄ ≤ V.card := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hVN
  have hVpos : (0 : ℝ) < (V.card : ℝ) := by
    have : 1 ≤ V.card := le_trans (Nat.le_add_left 1 _) hVN1
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one this
  have hV_ge : 1 / ε ≤ (V.card : ℝ) := by
    have hceil : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil _
    have hle : (Nat.ceil (1 / ε) : ℝ) ≤ (V.card : ℝ) := by
      exact_mod_cast le_trans (Nat.le_succ _) hVN1
    exact le_trans hceil hle
  have hG4 : ∀ L ∈ G, L ∈ linesWithPointsFor 4 (V : Set ℝ²) := fun L hL => (hG L hL).1
  let Gs1 := G.filter (fun L => ∃ p ∈ V, ∃ q ∈ V, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - (3 : ℝ) * p 0 = q 1 - (3 : ℝ) * q 0)
  let Gs2 := G.filter (fun L => ∃ p ∈ V, ∃ q ∈ V, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - (-3 : ℝ) * p 0 = q 1 - (-3 : ℝ) * q 0)
  let G₀ := G.filter (fun L => ∀ p ∈ V, ∀ q ∈ V, p ∈ L → q ∈ L → p ≠ q →
    p 1 - (3 : ℝ) * p 0 ≠ q 1 - (3 : ℝ) * q 0 ∧ p 1 - (-3 : ℝ) * p 0 ≠ q 1 - (-3 : ℝ) * q 0)
  have hcov : G ⊆ G₀ ∪ (Gs1 ∪ Gs2) := by
    intro L hL
    by_cases hq1 : ∃ p ∈ V, ∃ q ∈ V, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - (3 : ℝ) * p 0 = q 1 - (3 : ℝ) * q 0
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, hq1⟩))
    · by_cases hq2 : ∃ p ∈ V, ∃ q ∈ V, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - (-3 : ℝ) * p 0 = q 1 - (-3 : ℝ) * q 0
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
  have hG0_spec : ∀ L ∈ G₀, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
      (∃ x ∈ U 0, x ∈ L) ∧ (∃ y ∈ U 1, y ∈ L) := by
    intro L hL
    have hLG : L ∈ G := (Finset.mem_filter.mp hL).1
    exact ⟨(hG L hLG).1, (hG L hLG).2.1 0, (hG L hLG).2.1 1⟩
  have hproj : G₀.card ≤ ((U 0 ×ˢ U 1).filter (fun z => line[ℝ, z.1, z.2] ∈ G₀)).card :=
    h2 V (U 0) (U 1) G₀ (hUdisj 0 1 (by decide)) hG0_spec
  let E := (U 0 ×ˢ U 1).filter (fun z =>
    let L := line[ℝ, z.1, z.2]
    L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧ (∀ i, ∃ p ∈ U i, p ∈ L) ∧
    ∀ p ∈ V, ∀ q ∈ V, p ∈ L → q ∈ L → p ≠ q →
      p 0 ≠ q 0 ∧ p 1 ≠ q 1 ∧
      p 1 - (3 : ℝ) * p 0 ≠ q 1 - (3 : ℝ) * q 0 ∧
      p 1 - (-3 : ℝ) * p 0 ≠ q 1 - (-3 : ℝ) * q 0)
  have hsubE : (U 0 ×ˢ U 1).filter (fun z => line[ℝ, z.1, z.2] ∈ G₀) ⊆ E := by
    intro z hz
    obtain ⟨hzU, hLG0⟩ := Finset.mem_filter.mp hz
    obtain ⟨hLG, hnd⟩ := Finset.mem_filter.mp hLG0
    obtain ⟨h4, hUi, hax⟩ := hG _ hLG
    exact Finset.mem_filter.mpr ⟨hzU, h4, hUi, fun p hp q hq hpL hqL hpq =>
      ⟨(hax p hp q hq hpL hqL hpq).1, (hax p hp q hq hpL hqL hpq).2,
       (hnd p hp q hq hpL hqL hpq).1, (hnd p hp q hq hpL hqL hpq).2⟩⟩
  have hE_lb : (ε / 2) * (V.card : ℝ) ^ 2 ≤ (E.card : ℝ) := by
    have hle : G₀.card ≤ E.card := le_trans hproj (Finset.card_le_card hsubE)
    exact le_trans hG0_lb (by exact_mod_cast hle)
  have hlower := hN₃ V.card (U 0) (U 1) E hVN3
    (Finset.card_le_card (hUV 0)) (Finset.card_le_card (hUV 1))
    (Finset.filter_subset _ _) hE_lb
  have hupper := hN₄ V B hVN4 hdisj hnc hBK χ U hUV hUdisj hgen
  exact (not_lt_of_ge hlower) hupper

end OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R1_H3_R1_H3_R3
