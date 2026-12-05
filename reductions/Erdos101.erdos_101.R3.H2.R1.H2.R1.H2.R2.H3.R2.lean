import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R2
import Mathlib

/-!
# Axis-Parallel, Anchor-Incident, and Minimum-Degree Core Reduction for `Erdos101.erdos_101.R3.H2.R1.H2.R1.H2.R2.H3`

We genuinely decompose `OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R2.H3` into four load-bearing parts:
1. `H1` (axis-parallel line bound): any family of four-point lines of `V` contains at most
   `|V| / 4` vertical lines and at most `|V| / 4` horizontal lines.
2. `H2` (anchor-incident line bound): at most `|B| * |V|` four-point lines of `V` meet `B`.
3. `H3` (minimum-degree core extraction): iterative low-degree peeling extracts a subconfiguration
   `(V', G')` retaining half the line density where every line remains a four-point line of `V'`
   and every point of `V'` has linear degree in `G'`.
4. `H4` (structured core sparsity): rules out dense rainbow four-point line families on an
   anchor-avoiding, non-vertical, non-horizontal, linear-minimum-degree core for `0 < ε < 1 / 12`.

`main` closes `ε ≥ 1 / 12` unconditionally using the Steiner packing premise, strips axis-parallel
and anchor-incident lines via `H1` and `H2`, peels to a linear-minimum-degree core via `H3`, proves
that four-point saturation preserves the rainbow partition witnesses inside `V'`, and applies `H4`.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R2_H3_R2

open EuclideanGeometry Finset
open scoped EuclideanGeometry Classical

/-- Vertical and horizontal four-point line bounds on a finite planar set `V`. -/
def H1 : Prop :=
  ∀ (V : Finset ℝ²) (G : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ G, L ∈ linesWithPointsFor 4 (V : Set ℝ²)) →
    4 * (G.filter (fun L => ∃ p ∈ V, ∃ q ∈ V, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0)).card ≤ V.card ∧
    4 * (G.filter (fun L => ∃ p ∈ V, ∃ q ∈ V, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1)).card ≤ V.card

/-- Four-point lines of `V` meeting an anchor set `B` number at most `B.card * V.card`. -/
def H2 : Prop :=
  ∀ (V B : Finset ℝ²) (G : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ G, L ∈ linesWithPointsFor 4 (V : Set ℝ²)) →
    (G.filter (fun L => ∃ b ∈ B, b ∈ L)).card ≤ B.card * V.card

/-- Iterative minimum-degree peeling for a dense family of four-point lines of `V`. -/
def H3 : Prop :=
  ∀ (δ : ℝ), 0 < δ → ∀ (V : Finset ℝ²) (G : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ G, L ∈ linesWithPointsFor 4 (V : Set ℝ²)) →
    δ * (V.card : ℝ) ^ 2 ≤ (G.card : ℝ) →
    ∃ (V' : Finset ℝ²) (G' : Finset (AffineSubspace ℝ ℝ²)),
      V' ⊆ V ∧ G' ⊆ G ∧
      (δ / 2) * (V.card : ℝ) ^ 2 ≤ (G'.card : ℝ) ∧
      (∀ L ∈ G', L ∈ linesWithPointsFor 4 (V' : Set ℝ²)) ∧
      (∀ p ∈ V', (δ / 2) * (V.card : ℝ) ≤ ((G'.filter (fun L => p ∈ L)).card : ℝ))

/-- Residual sparsity on an anchor-avoiding, non-axis-aligned, linear-minimum-degree core for
`0 < ε < 1 / 12`. -/
def H4 : Prop :=
  ∀ K : ℕ, ∀ ε : ℝ, 0 < ε → ε < 1 / 12 → ∃ N : ℕ,
    ∀ V V' B : Finset ℝ², N ≤ V.card → V' ⊆ V → Disjoint V B →
    NonCollinearFor 5 ((V ∪ B : Finset ℝ²) : Set ℝ²) → B.card ^ 2 ≤ K * V.card →
    ∀ (χ : ℝ² → Fin 4 × Fin 4) (U : Fin 4 → Finset ℝ²),
    (∀ i, U i ⊆ V) → (∀ i j, i ≠ j → Disjoint (U i) (U j)) →
    (∀ i, ∀ p ∈ U i, ∃ w : Fin 4 → ℝ²,
      (∀ j, w j ∈ B ∧ χ (w j) = (i, j)) ∧
      line[ℝ, w 0, w 1] ≠ line[ℝ, w 2, w 3] ∧ p ∈ line[ℝ, w 0, w 1] ∧ p ∈ line[ℝ, w 2, w 3]) →
    ∀ G' : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ G', L ∈ linesWithPointsFor 4 (V' : Set ℝ²) ∧ L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
      (∀ b ∈ B, b ∉ L) ∧
      (∀ p ∈ V', ∀ q ∈ V', p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) ∧
      (∀ i, ∃ p ∈ U i ∩ V', p ∈ L)) →
    (∀ p ∈ V', (ε / 4) * (V.card : ℝ) ≤ ((G'.filter (fun L => p ∈ L)).card : ℝ)) →
    (G'.card : ℝ) < (ε / 4) * (V.card : ℝ) ^ 2

lemma four_point_subset_eq {V V' : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hsub : V' ⊆ V)
    (hV : L ∈ linesWithPointsFor 4 (V : Set ℝ²))
    (hV' : L ∈ linesWithPointsFor 4 (V' : Set ℝ²)) :
    (↑L : Set ℝ²) ∩ (V' : Set ℝ²) = (↑L : Set ℝ²) ∩ (V : Set ℝ²) := by
  have hss : (↑L : Set ℝ²) ∩ (V' : Set ℝ²) ⊆ (↑L : Set ℝ²) ∩ (V : Set ℝ²) :=
    Set.inter_subset_inter_right _ (Finset.coe_subset.mpr hsub)
  have hfin : ((↑L : Set ℝ²) ∩ (V : Set ℝ²)).Finite :=
    (Finset.finite_toSet V).subset Set.inter_subset_right
  exact Set.eq_of_subset_of_ncard_le hss (by rw [hV.2, hV'.2]) hfin

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R2.H3 := by
  intro h1 h2 h3 h4 hSteiner _hInc K ε hε
  by_cases hε12 : ε < 1 / 12
  · obtain ⟨N₄, hN₄⟩ := h4 K ε hε hε12
    let N₁ := Nat.ceil (4 / ε) + 1
    let N₂ := Nat.ceil (16 * (K : ℝ) / ε ^ 2) + 1
    refine ⟨max N₄ (max N₁ N₂), ?_⟩
    intro V B hVN hdisj hnc hBK χ U hUV hUdisj hgen G hG
    by_contra hnot
    push Not at hnot
    have hVN4 : N₄ ≤ V.card := le_trans (le_max_left _ _) hVN
    have hVN1 : N₁ ≤ V.card := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hVN
    have hVN2 : N₂ ≤ V.card := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hVN
    have hV_ge_4 : 4 / ε ≤ (V.card : ℝ) := by
      have hceil : 4 / ε ≤ (Nat.ceil (4 / ε) : ℝ) := Nat.le_ceil _
      have hle : (Nat.ceil (4 / ε) : ℝ) ≤ (V.card : ℝ) := by
        exact_mod_cast le_trans (Nat.le_succ _) hVN1
      exact le_trans hceil hle
    have hV_ge_K : 16 * (K : ℝ) / ε ^ 2 ≤ (V.card : ℝ) := by
      have hceil : 16 * (K : ℝ) / ε ^ 2 ≤ (Nat.ceil (16 * (K : ℝ) / ε ^ 2) : ℝ) := Nat.le_ceil _
      have hle : (Nat.ceil (16 * (K : ℝ) / ε ^ 2) : ℝ) ≤ (V.card : ℝ) := by
        exact_mod_cast le_trans (Nat.le_succ _) hVN2
      exact le_trans hceil hle
    have hVpos : (0 : ℝ) < (V.card : ℝ) := by
      have : 1 ≤ V.card := le_trans (Nat.le_add_left 1 _) hVN1
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one this
    have hG4 : ∀ L ∈ G, L ∈ linesWithPointsFor 4 (V : Set ℝ²) := fun L hL => (hG L hL).1
    let Gv := G.filter (fun L => ∃ p ∈ V, ∃ q ∈ V, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0)
    let Gh := G.filter (fun L => ∃ p ∈ V, ∃ q ∈ V, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1)
    let Gb := G.filter (fun L => ∃ b ∈ B, b ∈ L)
    let G₀ := G.filter (fun L => (∀ b ∈ B, b ∉ L) ∧
      ∀ p ∈ V, ∀ q ∈ V, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1)
    have hcover : G ⊆ G₀ ∪ (Gv ∪ (Gh ∪ Gb)) := by
      intro L hL
      by_cases hb : ∃ b ∈ B, b ∈ L
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hL, hb⟩)))
      · by_cases hv : ∃ p ∈ V, ∃ q ∈ V, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, hv⟩))
        · by_cases hh : ∃ p ∈ V, ∃ q ∈ V, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨hL, hh⟩)))
          · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, ?_, ?_⟩)
            · intro b hbB hbL; exact hb ⟨b, hbB, hbL⟩
            · intro p hp q hq hpL hqL hpq
              exact ⟨fun h0 => hv ⟨p, hp, q, hq, hpL, hqL, hpq, h0⟩,
                     fun h1 => hh ⟨p, hp, q, hq, hpL, hqL, hpq, h1⟩⟩
    have hcard_le : G.card ≤ G₀.card + Gv.card + Gh.card + Gb.card := by
      have h1u := Finset.card_le_card hcover
      have h2u := Finset.card_union_le G₀ (Gv ∪ (Gh ∪ Gb))
      have h3u := Finset.card_union_le Gv (Gh ∪ Gb)
      have h4u := Finset.card_union_le Gh Gb
      omega
    obtain ⟨hGv_le, hGh_le⟩ := h1 V G hG4
    have hGb_le : Gb.card ≤ B.card * V.card := h2 V B G hG4
    have hGv_r : (Gv.card : ℝ) ≤ (V.card : ℝ) / 4 := by
      have : (4 : ℝ) * (Gv.card : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hGv_le
      linarith
    have hGh_r : (Gh.card : ℝ) ≤ (V.card : ℝ) / 4 := by
      have : (4 : ℝ) * (Gh.card : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hGh_le
      linarith
    have h4le : (4 : ℝ) ≤ ε * (V.card : ℝ) := by
      have := (div_le_iff₀ hε).mp hV_ge_4
      linarith
    have hVhalf : (V.card : ℝ) / 2 ≤ (ε / 4) * (V.card : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right h4le (le_of_lt hVpos)
      linarith
    have hB_le : (B.card : ℝ) ≤ (ε / 4) * (V.card : ℝ) := by
      have hBK_r : (B.card : ℝ) ^ 2 ≤ (K : ℝ) * (V.card : ℝ) := by exact_mod_cast hBK
      have hK_le : 16 * (K : ℝ) ≤ ε ^ 2 * (V.card : ℝ) := by
        have := (div_le_iff₀ (sq_pos_of_pos hε)).mp hV_ge_K
        linarith
      have hsq : (B.card : ℝ) ^ 2 ≤ ((ε / 4) * (V.card : ℝ)) ^ 2 := by
        have : (K : ℝ) * (V.card : ℝ) ≤ (ε / 4) ^ 2 * (V.card : ℝ) ^ 2 := by
          have := mul_le_mul_of_nonneg_right hK_le (le_of_lt hVpos)
          linarith
        nlinarith
      nlinarith [Nat.cast_nonneg (α := ℝ) B.card]
    have hGb_r : (Gb.card : ℝ) ≤ (ε / 4) * (V.card : ℝ) ^ 2 := by
      have h1r : (Gb.card : ℝ) ≤ (B.card : ℝ) * (V.card : ℝ) := by exact_mod_cast hGb_le
      have h2r : (B.card : ℝ) * (V.card : ℝ) ≤ ((ε / 4) * (V.card : ℝ)) * (V.card : ℝ) :=
        mul_le_mul_of_nonneg_right hB_le (le_of_lt hVpos)
      linarith
    have hG0_lb : (ε / 2) * (V.card : ℝ) ^ 2 ≤ (G₀.card : ℝ) := by
      have hcr : (G.card : ℝ) ≤ (G₀.card : ℝ) + (Gv.card : ℝ) + (Gh.card : ℝ) + (Gb.card : ℝ) := by
        exact_mod_cast hcard_le
      linarith
    have hG04 : ∀ L ∈ G₀, L ∈ linesWithPointsFor 4 (V : Set ℝ²) :=
      fun L hL => hG4 L (Finset.mem_filter.mp hL).1
    obtain ⟨V', G', hV'V, hG'G0, hG'lb, hG'4, hdeg⟩ := h3 (ε / 2) (by linarith) V G₀ hG04 hG0_lb
    have hε4 : ε / 2 / 2 = ε / 4 := by ring
    rw [hε4] at hG'lb
    have hdeg' : ∀ p ∈ V', (ε / 4) * (V.card : ℝ) ≤ ((G'.filter (fun L => p ∈ L)).card : ℝ) := by
      intro p hp
      have := hdeg p hp
      rwa [hε4] at this
    have hG'spec : ∀ L ∈ G', L ∈ linesWithPointsFor 4 (V' : Set ℝ²) ∧
        L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧ (∀ b ∈ B, b ∉ L) ∧
        (∀ p ∈ V', ∀ q ∈ V', p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) ∧
        (∀ i, ∃ p ∈ U i ∩ V', p ∈ L) := by
      intro L hL
      have hLG0 : L ∈ G₀ := hG'G0 hL
      obtain ⟨hLG, hnoB, hnoVH⟩ := Finset.mem_filter.mp hLG0
      have hLV : L ∈ linesWithPointsFor 4 (V : Set ℝ²) := hG4 L hLG
      have hLV' : L ∈ linesWithPointsFor 4 (V' : Set ℝ²) := hG'4 L hL
      refine ⟨hLV', hLV, hnoB, fun p hp q hq => hnoVH p (hV'V hp) q (hV'V hq), ?_⟩
      intro i
      obtain ⟨p, hpUi, hpL⟩ := (hG L hLG).2 i
      have hpeq := four_point_subset_eq hV'V hLV hLV'
      have hpV : p ∈ (↑L : Set ℝ²) ∩ (V : Set ℝ²) := ⟨hpL, Finset.mem_coe.mpr (hUV i hpUi)⟩
      rw [← hpeq] at hpV
      exact ⟨p, Finset.mem_inter.mpr ⟨hpUi, Finset.mem_coe.mp hpV.2⟩, hpL⟩
    have hlt := hN₄ V V' B hVN4 hV'V hdisj hnc hBK χ U hUV hUdisj hgen G' hG'spec hdeg'
    linarith
  · refine ⟨1, ?_⟩
    intro V B hV1 _ _ _ χ U _ _ _ G hG
    have hSt := hSteiner V G (fun L hL => (hG L hL).1)
    have hlt_nat : 12 * G.card < V.card * V.card := by
      have hsub : V.card * V.card - V.card < V.card * V.card := by
        have hpos : 0 < V.card := lt_of_lt_of_le Nat.zero_lt_one hV1
        have hle : V.card ≤ V.card * V.card := Nat.le_mul_self V.card
        omega
      exact lt_of_le_of_lt hSt hsub
    have hlt_r : (12 : ℝ) * (G.card : ℝ) < (V.card : ℝ) ^ 2 := by
      have h : ((12 * G.card : ℕ) : ℝ) < ((V.card * V.card : ℕ) : ℝ) := by exact_mod_cast hlt_nat
      push_cast at h
      nlinarith
    have hge12 : (1 : ℝ) / 12 ≤ ε := not_lt.mp hε12
    nlinarith [sq_nonneg (V.card : ℝ)]

end OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R2_H3_R2
