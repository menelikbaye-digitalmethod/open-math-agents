import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R1_H3_R2

/-!
# Slope Elimination, Rainbow Secant Projection, and Cauchy-Schwarz for `Erdos101.erdos_101.R1.H1.R2.H2.R1.H2.R1.H3.R2.H2`

We decompose `OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R1_H3_R2.H2` into four distinct steps:
1. `H1`: Parallel-pencil four-point line bounds for slopes `1` and `-1` on `S`.
2. `H2`: Injective secant projection from 4-partite lines into `W0 ×ˢ W1`.
3. `H3`: Dense bipartite Cauchy-Schwarz common-neighbor extraction on `W0 ×ˢ W1`.
4. `H4`: Algebraic curve capture on `W0` from dense non-slope-`(1, -1)` common-neighbor pairs.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R1_H3_R2_H2_R1

open EuclideanGeometry MvPolynomial Finset
open scoped EuclideanGeometry Classical

/-- Parallel-pencil four-point line bounds for slopes `1` and `-1`. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    4 * (A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - (1 : ℝ) * p 0 = q 1 - (1 : ℝ) * q 0)).card ≤ S.card ∧
    4 * (A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - (-1 : ℝ) * p 0 = q 1 - (-1 : ℝ) * q 0)).card ≤ S.card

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

/-- Algebraic curve capture on `W0` from dense non-slope-`(1, -1)` common-neighbor pairs. -/
def H4 : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S W0 W1 W2 W3 : Finset ℝ², N ≤ S.card →
      W0 ⊆ S → W1 ⊆ S → W2 ⊆ S → W3 ⊆ S →
      Disjoint W0 W1 → Disjoint W0 W2 → Disjoint W0 W3 →
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      NonCollinearFor 5 (S : Set ℝ²) →
      let E := (W0 ×ˢ W1).filter (fun z =>
        let L := line[ℝ, z.1, z.2]
        L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        (W0.filter (fun p => p ∈ L)).card = 1 ∧ (W1.filter (fun p => p ∈ L)).card = 1 ∧
        (W2.filter (fun p => p ∈ L)).card = 1 ∧ (W3.filter (fun p => p ∈ L)).card = 1 ∧
        (∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q →
          p 1 - (1 : ℝ) * p 0 ≠ q 1 - (1 : ℝ) * q 0 ∧ p 1 - (-1 : ℝ) * p 0 ≠ q 1 - (-1 : ℝ) * q 0))
      κ * (S.card : ℝ) ^ 2 ≤ (((W0 ×ˢ W0).filter (fun c => c.1 ≠ c.2 ∧
        κ * (S.card : ℝ) ≤ ((W1.filter (fun t => (c.1, t) ∈ E ∧ (c.2, t) ∈ E)).card : ℝ))).card : ℝ) →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        c * S.card ≤ (W0.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R1_H3_R2.H2 := by
  intro h1 h2 h3 h4 η hη
  obtain ⟨κ, hκ, N₃, hN₃⟩ := h3 (η / 2) (by linarith)
  obtain ⟨d, c, hc, N₄, hN₄⟩ := h4 κ hκ
  let N₁ := Nat.ceil (1 / η) + 1
  refine ⟨d, c, hc, max (max N₃ N₄) N₁, ?_⟩
  intro S W0 W1 W2 W3 hSN hW0 hW1 hW2 hW3 hd01 hd02 hd03 hd12 hd13 hd23 hnc _hmel _ _ _ _ B hBcard hB _
  have hN34 : max N₃ N₄ ≤ S.card := le_trans (le_max_left _ _) hSN
  have hN1 : N₁ ≤ S.card := le_trans (le_max_right _ _) hSN
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by
    have : 1 ≤ S.card := le_trans (Nat.le_add_left 1 _) hN1
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one this
  have hSge : (1 : ℝ) / η ≤ (S.card : ℝ) := by
    have hceil : (1 : ℝ) / η ≤ (Nat.ceil ((1 : ℝ) / η) : ℝ) := Nat.le_ceil _
    have hle : (Nat.ceil ((1 : ℝ) / η) : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast le_trans (Nat.le_succ _) hN1
    exact le_trans hceil hle
  have hB4 : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) := fun L hL => (hB L hL).1
  let Bs1 := B.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - (1 : ℝ) * p 0 = q 1 - (1 : ℝ) * q 0)
  let Bs2 := B.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - (-1 : ℝ) * p 0 = q 1 - (-1 : ℝ) * q 0)
  let B₀ := B.filter (fun L => ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q →
    p 1 - (1 : ℝ) * p 0 ≠ q 1 - (1 : ℝ) * q 0 ∧ p 1 - (-1 : ℝ) * p 0 ≠ q 1 - (-1 : ℝ) * q 0)
  have hcov : B ⊆ B₀ ∪ (Bs1 ∪ Bs2) := by
    intro L hL
    by_cases hq1 : ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - (1 : ℝ) * p 0 = q 1 - (1 : ℝ) * q 0
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, hq1⟩))
    · by_cases hq2 : ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - (-1 : ℝ) * p 0 = q 1 - (-1 : ℝ) * q 0
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, hq2⟩))
      · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, ?_⟩)
        intro p hp q hq hpL hqL hpq
        exact ⟨fun h => hq1 ⟨p, hp, q, hq, hpL, hqL, hpq, h⟩,
               fun h => hq2 ⟨p, hp, q, hq, hpL, hqL, hpq, h⟩⟩
  have hcard_le : B.card ≤ B₀.card + Bs1.card + Bs2.card := by
    have h1u := Finset.card_le_card hcov
    have h2u := Finset.card_union_le B₀ (Bs1 ∪ Bs2)
    have h3u := Finset.card_union_le Bs1 Bs2
    omega
  obtain ⟨hBs1, hBs2⟩ := h1 S B hB4
  have hBs1_r : (Bs1.card : ℝ) ≤ (S.card : ℝ) / 4 := by
    have hcast : ((4 * Bs1.card : ℕ) : ℝ) ≤ (S.card : ℝ) := Nat.cast_le.mpr hBs1
    push_cast at hcast
    linarith
  have hBs2_r : (Bs2.card : ℝ) ≤ (S.card : ℝ) / 4 := by
    have hcast : ((4 * Bs2.card : ℕ) : ℝ) ≤ (S.card : ℝ) := Nat.cast_le.mpr hBs2
    push_cast at hcast
    linarith
  have h1le : (1 : ℝ) ≤ η * (S.card : ℝ) := by
    have := (div_le_iff₀ hη).mp hSge; linarith
  have hShalf : (S.card : ℝ) / 2 ≤ (η / 2) * (S.card : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_right h1le (le_of_lt hSpos); linarith
  have hB0_lb : (η / 2) * (S.card : ℝ) ^ 2 ≤ (B₀.card : ℝ) := by
    have hcr : (B.card : ℝ) ≤ (B₀.card : ℝ) + (Bs1.card : ℝ) + (Bs2.card : ℝ) := by exact_mod_cast hcard_le
    linarith
  have hproj : B₀.card ≤ ((W0 ×ˢ W1).filter (fun z => line[ℝ, z.1, z.2] ∈ B₀)).card :=
    h2 S W0 W1 B₀ hd01 (fun L hL => by
      have hLB : L ∈ B := (Finset.mem_filter.mp hL).1
      obtain ⟨h4, hc0, hc1, _, _⟩ := hB L hLB
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (W0.filter (fun p => p ∈ L)).card)
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (W1.filter (fun p => p ∈ L)).card)
      exact ⟨h4, ⟨x, (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩,
                 ⟨y, (Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2⟩⟩)
  let E := (W0 ×ˢ W1).filter (fun z =>
    let L := line[ℝ, z.1, z.2]
    L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    (W0.filter (fun p => p ∈ L)).card = 1 ∧ (W1.filter (fun p => p ∈ L)).card = 1 ∧
    (W2.filter (fun p => p ∈ L)).card = 1 ∧ (W3.filter (fun p => p ∈ L)).card = 1 ∧
    (∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q →
      p 1 - (1 : ℝ) * p 0 ≠ q 1 - (1 : ℝ) * q 0 ∧ p 1 - (-1 : ℝ) * p 0 ≠ q 1 - (-1 : ℝ) * q 0))
  have hEsub : (W0 ×ˢ W1).filter (fun z => line[ℝ, z.1, z.2] ∈ B₀) ⊆ E := by
    intro z hz
    obtain ⟨hzW, hzB0⟩ := Finset.mem_filter.mp hz
    obtain ⟨hzB, hnd⟩ := Finset.mem_filter.mp hzB0
    obtain ⟨h4, hc0, hc1, hc2, hc3⟩ := hB _ hzB
    exact Finset.mem_filter.mpr ⟨hzW, h4, hc0, hc1, hc2, hc3, hnd⟩
  have hE_lb : (η / 2) * (S.card : ℝ) ^ 2 ≤ (E.card : ℝ) := by
    have hle : B₀.card ≤ E.card := le_trans hproj (Finset.card_le_card hEsub)
    exact le_trans hB0_lb (by exact_mod_cast hle)
  have hgood_lb := hN₃ S.card W0 W1 E (le_trans (le_max_left _ _) hN34)
    (Finset.card_le_card hW0) (Finset.card_le_card hW1) (Finset.filter_subset _ _) hE_lb
  exact hN₄ S W0 W1 W2 W3 (le_trans (le_max_right _ _) hN34)
    hW0 hW1 hW2 hW3 hd01 hd02 hd03 hd12 hd13 hd23 hnc hgood_lb

end OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R1_H3_R2_H2_R1
