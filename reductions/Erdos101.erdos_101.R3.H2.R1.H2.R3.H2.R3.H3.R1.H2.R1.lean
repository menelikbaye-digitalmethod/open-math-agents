import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R3_H3_R1

/-!
# Slope Elimination, Rainbow Secant Projection, and Cauchy-Schwarz Core for `Erdos101.erdos_101.R3.H2.R1.H2.R3.H2.R3.H3.R1.H2`

We decompose `OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R3_H3_R1.H2` into four distinct steps:
1. `H1`: Parallel-pencil four-point line bounds for slopes `1` and `-1` on `V`.
2. `H2`: Injective secant projection of 4-partite lines onto `V0 ×ˢ V1`.
3. `H3`: Dense bipartite Cauchy-Schwarz common-neighbor extraction on `V0 ×ˢ V1`.
4. `H4`: Subquadratic common-neighbor sparsity for non-slope-`(1, -1)` 4-partite four-point secants.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R3_H3_R1_H2_R1

open EuclideanGeometry Finset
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

/-- Subquadratic common-neighbor sparsity for non-slope-`(1, -1)` 4-partite four-point secants. -/
def H4 : Prop :=
  ∀ K : ℕ, ∀ κ : ℝ, 0 < κ → ∃ N : ℕ, ∀ V B : Finset ℝ²,
    N ≤ V.card → Disjoint V B → NonCollinearFor 5 ((V ∪ B : Finset ℝ²) : Set ℝ²) →
    B.card ^ 2 ≤ K * V.card →
    (∀ a ∈ B, ∀ b ∈ B, a ≠ b → (V.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 2) →
    (∀ p ∈ V, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    ∀ V0 V1 V2 V3 : Finset ℝ²,
      V0 ⊆ V ∧ V1 ⊆ V ∧ V2 ⊆ V ∧ V3 ⊆ V →
      Disjoint V0 V1 ∧ Disjoint V0 V2 ∧ Disjoint V0 V3 ∧
      Disjoint V1 V2 ∧ Disjoint V1 V3 ∧ Disjoint V2 V3 →
      let E := (V0 ×ˢ V1).filter (fun z =>
        let L := line[ℝ, z.1, z.2]
        L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
        (V0.filter (fun p => p ∈ L)).card = 1 ∧ (V1.filter (fun p => p ∈ L)).card = 1 ∧
        (V2.filter (fun p => p ∈ L)).card = 1 ∧ (V3.filter (fun p => p ∈ L)).card = 1 ∧
        ∀ p ∈ V, ∀ q ∈ V, p ∈ L → q ∈ L → p ≠ q →
          p 1 - (1 : ℝ) * p 0 ≠ q 1 - (1 : ℝ) * q 0 ∧ p 1 - (-1 : ℝ) * p 0 ≠ q 1 - (-1 : ℝ) * q 0)
      (((V0 ×ˢ V0).filter (fun c => c.1 ≠ c.2 ∧
        κ * (V.card : ℝ) ≤ ((V1.filter (fun t => (c.1, t) ∈ E ∧ (c.2, t) ∈ E)).card : ℝ))).card : ℝ)
        < κ * (V.card : ℝ) ^ 2

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R3_H3_R1.H2 := by
  intro h1 h2 h3 h4 _p1 _p2 K η hη
  obtain ⟨κ, hκ, N₃, hN₃⟩ := h3 (η / 2) (by linarith)
  obtain ⟨N₄, hN₄⟩ := h4 K κ hκ
  let N₁ := Nat.ceil (1 / η) + 1
  refine ⟨max (max N₃ N₄) N₁, ?_⟩
  intro V B hVN hdisj hnc _hmel hBK hline2 hgen V0 V1 V2 V3 hVsub hVdisj _ _ _ _ A hAcard hA _ _ _ _
  have hN34 : max N₃ N₄ ≤ V.card := le_trans (le_max_left _ _) hVN
  have hN1 : N₁ ≤ V.card := le_trans (le_max_right _ _) hVN
  have hVpos : (0 : ℝ) < (V.card : ℝ) := by
    have : 1 ≤ V.card := le_trans (Nat.le_add_left 1 _) hN1
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one this
  have hVge : (1 : ℝ) / η ≤ (V.card : ℝ) := by
    have hceil : (1 : ℝ) / η ≤ (Nat.ceil ((1 : ℝ) / η) : ℝ) := Nat.le_ceil _
    have hle : (Nat.ceil ((1 : ℝ) / η) : ℝ) ≤ (V.card : ℝ) := by
      exact_mod_cast le_trans (Nat.le_succ _) hN1
    exact le_trans hceil hle
  have hA4 : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²) := fun L hL => (hA L hL).1
  let As1 := A.filter (fun L => ∃ p ∈ V, ∃ q ∈ V, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - (1 : ℝ) * p 0 = q 1 - (1 : ℝ) * q 0)
  let As2 := A.filter (fun L => ∃ p ∈ V, ∃ q ∈ V, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - (-1 : ℝ) * p 0 = q 1 - (-1 : ℝ) * q 0)
  let A₀ := A.filter (fun L => ∀ p ∈ V, ∀ q ∈ V, p ∈ L → q ∈ L → p ≠ q →
    p 1 - (1 : ℝ) * p 0 ≠ q 1 - (1 : ℝ) * q 0 ∧ p 1 - (-1 : ℝ) * p 0 ≠ q 1 - (-1 : ℝ) * q 0)
  have hcov : A ⊆ A₀ ∪ (As1 ∪ As2) := by
    intro L hL
    by_cases hq1 : ∃ p ∈ V, ∃ q ∈ V, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - (1 : ℝ) * p 0 = q 1 - (1 : ℝ) * q 0
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, hq1⟩))
    · by_cases hq2 : ∃ p ∈ V, ∃ q ∈ V, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - (-1 : ℝ) * p 0 = q 1 - (-1 : ℝ) * q 0
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, hq2⟩))
      · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, ?_⟩)
        intro p hp q hq hpL hqL hpq
        exact ⟨fun h => hq1 ⟨p, hp, q, hq, hpL, hqL, hpq, h⟩,
               fun h => hq2 ⟨p, hp, q, hq, hpL, hqL, hpq, h⟩⟩
  have hcard_le : A.card ≤ A₀.card + As1.card + As2.card := by
    have h1u := Finset.card_le_card hcov
    have h2u := Finset.card_union_le A₀ (As1 ∪ As2)
    have h3u := Finset.card_union_le As1 As2
    omega
  obtain ⟨hAs1, hAs2⟩ := h1 V A hA4
  have hAs1_r : (As1.card : ℝ) ≤ (V.card : ℝ) / 4 := by
    have hcast : ((4 * As1.card : ℕ) : ℝ) ≤ (V.card : ℝ) := Nat.cast_le.mpr hAs1
    push_cast at hcast
    linarith
  have hAs2_r : (As2.card : ℝ) ≤ (V.card : ℝ) / 4 := by
    have hcast : ((4 * As2.card : ℕ) : ℝ) ≤ (V.card : ℝ) := Nat.cast_le.mpr hAs2
    push_cast at hcast
    linarith
  have h1le : (1 : ℝ) ≤ η * (V.card : ℝ) := by
    have := (div_le_iff₀ hη).mp hVge; linarith
  have hVhalf : (V.card : ℝ) / 2 ≤ (η / 2) * (V.card : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_right h1le (le_of_lt hVpos); linarith
  have hA0_lb : (η / 2) * (V.card : ℝ) ^ 2 ≤ (A₀.card : ℝ) := by
    have hcr : (A.card : ℝ) ≤ (A₀.card : ℝ) + (As1.card : ℝ) + (As2.card : ℝ) := by exact_mod_cast hcard_le
    linarith
  have hproj : A₀.card ≤ ((V0 ×ˢ V1).filter (fun z => line[ℝ, z.1, z.2] ∈ A₀)).card :=
    h2 V V0 V1 A₀ hVdisj.1 (fun L hL => by
      have hLA : L ∈ A := (Finset.mem_filter.mp hL).1
      obtain ⟨h4, hc0, hc1, _, _⟩ := hA L hLA
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (V0.filter (fun p => p ∈ L)).card)
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (V1.filter (fun p => p ∈ L)).card)
      exact ⟨h4, ⟨x, (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩,
                 ⟨y, (Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2⟩⟩)
  let E := (V0 ×ˢ V1).filter (fun z =>
    let L := line[ℝ, z.1, z.2]
    L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
    (V0.filter (fun p => p ∈ L)).card = 1 ∧ (V1.filter (fun p => p ∈ L)).card = 1 ∧
    (V2.filter (fun p => p ∈ L)).card = 1 ∧ (V3.filter (fun p => p ∈ L)).card = 1 ∧
    ∀ p ∈ V, ∀ q ∈ V, p ∈ L → q ∈ L → p ≠ q →
      p 1 - (1 : ℝ) * p 0 ≠ q 1 - (1 : ℝ) * q 0 ∧ p 1 - (-1 : ℝ) * p 0 ≠ q 1 - (-1 : ℝ) * q 0)
  have hEsub : (V0 ×ˢ V1).filter (fun z => line[ℝ, z.1, z.2] ∈ A₀) ⊆ E := by
    intro z hz
    obtain ⟨hzV, hzA0⟩ := Finset.mem_filter.mp hz
    obtain ⟨hzA, hnd⟩ := Finset.mem_filter.mp hzA0
    obtain ⟨h4, hc0, hc1, hc2, hc3⟩ := hA _ hzA
    exact Finset.mem_filter.mpr ⟨hzV, h4, hc0, hc1, hc2, hc3, hnd⟩
  have hE_lb : (η / 2) * (V.card : ℝ) ^ 2 ≤ (E.card : ℝ) := by
    have hle : A₀.card ≤ E.card := le_trans hproj (Finset.card_le_card hEsub)
    exact le_trans hA0_lb (by exact_mod_cast hle)
  have hlower := hN₃ V.card V0 V1 E (le_trans (le_max_left _ _) hN34)
    (Finset.card_le_card hVsub.1) (Finset.card_le_card hVsub.2.1) (Finset.filter_subset _ _) hE_lb
  have hupper := hN₄ V B (le_trans (le_max_right _ _) hN34) hdisj hnc hBK hline2 hgen V0 V1 V2 V3 hVsub hVdisj
  linarith

end OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R3_H3_R1_H2_R1
