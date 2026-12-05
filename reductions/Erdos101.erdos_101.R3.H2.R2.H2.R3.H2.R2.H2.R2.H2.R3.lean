import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R2

/-!
# 4-Partite Rainbow Averaging and Cauchy-Schwarz Core for `Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R2.H2.R2.H2`

We decompose `OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R2.H2` into four distinct steps:
1. `H1`: Probabilistic 4-partite rainbow averaging (`3 * |L| ≤ 32 * |L_rainbow|`).
2. `H2`: Injective secant projection from rainbow four-point lines into `P 0 ×ˢ P 1`.
3. `H3`: Dense bipartite Cauchy-Schwarz common-neighbor extraction.
4. `H4`: Subquadratic common-neighbor sparsity on rainbow `B`-avoiding four-point secants in `U`.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R2_H2_R3

open EuclideanGeometry Finset
open scoped EuclideanGeometry Classical

/-- Probabilistic 4-partite rainbow averaging for four-point lines. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∃ (P : Fin 4 → Finset ℝ²),
      (∀ i, P i ⊆ S) ∧ (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
      3 * A.card ≤ 32 * (A.filter (fun L => ∀ i : Fin 4, ∃ p ∈ P i, p ∈ L)).card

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

/-- Subquadratic common-neighbor sparsity for rainbow `B`-avoiding four-point secants in `U`. -/
def H4 : Prop :=
  ∀ s C : ℕ, 7 ≤ s → ∀ κ : ℝ, 0 < κ → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ C * T.card →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    (∀ G ⊆ B,
      let U := T.filter fun p => ¬ (p ∈ G ∨ ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d])
      (∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²),
        3 ≤ ((T.filter fun p => p ∈ L).filter (fun p => p ∉ U)).card →
        ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ line[ℝ, a, b] = L) →
      T.card ^ 2 ≤ s * U.card ^ 2) →
    ∀ (U : Finset ℝ²) (P : Fin 4 → Finset ℝ²),
      U ⊆ T → T.card ≤ 4 * s * U.card →
      (∀ i, P i ⊆ U) → (∀ i j, i ≠ j → Disjoint (P i) (P j)) →
      let E := (P 0 ×ˢ P 1).filter (fun z =>
        let l := line[ℝ, z.1, z.2]
        l ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧ (∀ b ∈ B, b ∉ l) ∧ (∀ i, ∃ p ∈ P i, p ∈ l))
      (((P 0 ×ˢ P 0).filter (fun c => c.1 ≠ c.2 ∧
        κ * (T.card : ℝ) ≤ (((P 1).filter (fun t => (c.1, t) ∈ E ∧ (c.2, t) ∈ E)).card : ℝ))).card : ℝ)
        < κ * (T.card : ℝ) ^ 2

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R2.H2 := by
  intro h1 h2 h3 h4 s C hs
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  obtain ⟨κ, hκ, N₃, hN₃⟩ := h3 (3 / (128 * (s : ℝ))) (by positivity)
  obtain ⟨N₄, hN₄⟩ := h4 s C hs κ hκ
  refine ⟨max N₃ N₄, ?_⟩
  intro T B hTN hnc hBT hBC hcovT hshr U L hUT hTU hTL hL _hdegU
  have hL4 : ∀ l ∈ L, l ∈ linesWithPointsFor 4 (U : Set ℝ²) := fun l hl => (hL l hl).1
  obtain ⟨P, hPU, hPdisj, hrain⟩ := h1 U L hL4
  let Lr := L.filter (fun l => ∀ i : Fin 4, ∃ p ∈ P i, p ∈ l)
  have hTL_r : (T.card : ℝ) ^ 2 ≤ 4 * (s : ℝ) * (L.card : ℝ) := by
    have h : ((T.card ^ 2 : ℕ) : ℝ) ≤ ((4 * s * L.card : ℕ) : ℝ) := by exact_mod_cast hTL
    push_cast at h; linarith
  have hLr_lb : (3 / (128 * (s : ℝ))) * (T.card : ℝ) ^ 2 ≤ (Lr.card : ℝ) := by
    have h1r : (3 : ℝ) * (L.card : ℝ) ≤ (32 : ℝ) * (Lr.card : ℝ) := by exact_mod_cast hrain
    have hmul : (3 : ℝ) * (T.card : ℝ) ^ 2 ≤ (128 * (s : ℝ)) * (Lr.card : ℝ) := by nlinarith
    have hpos : (0 : ℝ) < 128 * (s : ℝ) := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
    linarith
  have hproj : Lr.card ≤ ((P 0 ×ˢ P 1).filter (fun z => line[ℝ, z.1, z.2] ∈ Lr)).card :=
    h2 U (P 0) (P 1) Lr (hPdisj 0 1 (by decide)) (fun l hl => by
      obtain ⟨hlL, hlP⟩ := Finset.mem_filter.mp hl
      exact ⟨hL4 l hlL, hlP 0, hlP 1⟩)
  let E := (P 0 ×ˢ P 1).filter (fun z =>
    let l := line[ℝ, z.1, z.2]
    l ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧ (∀ b ∈ B, b ∉ l) ∧ (∀ i, ∃ p ∈ P i, p ∈ l))
  have hEsub : (P 0 ×ˢ P 1).filter (fun z => line[ℝ, z.1, z.2] ∈ Lr) ⊆ E := by
    intro z hz
    obtain ⟨hzP, hzLr⟩ := Finset.mem_filter.mp hz
    obtain ⟨hzL, hzR⟩ := Finset.mem_filter.mp hzLr
    exact Finset.mem_filter.mpr ⟨hzP, (hL _ hzL).1, (hL _ hzL).2, hzR⟩
  have hE_lb : (3 / (128 * (s : ℝ))) * (T.card : ℝ) ^ 2 ≤ (E.card : ℝ) := by
    have hle : Lr.card ≤ E.card := le_trans hproj (Finset.card_le_card hEsub)
    exact le_trans hLr_lb (by exact_mod_cast hle)
  have hUT_c : U.card ≤ T.card := Finset.card_le_card hUT
  have hlower := hN₃ T.card (P 0) (P 1) E (le_trans (le_max_left _ _) hTN)
    (le_trans (Finset.card_le_card (hPU 0)) hUT_c)
    (le_trans (Finset.card_le_card (hPU 1)) hUT_c)
    (Finset.filter_subset _ _) hE_lb
  have hupper := hN₄ T B (le_trans (le_max_right _ _) hTN) hnc hBT hBC hcovT hshr U P hUT hTU hPU hPdisj
  linarith

end OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R2_H2_R3
