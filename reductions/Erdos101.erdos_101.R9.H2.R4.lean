import OMAReductions.R_Erdos101_erdos_101_R9

-- Reduction Erdos101.erdos_101.R9.H2.R4 of step Erdos101.erdos_101.R9.H2
-- Credit: @Oceanswave

/-!
# Projective `ℝ³` Cross-Product Packing and Iterative Minimum-Degree Peeling (`R9.H2.R4`)

Reduces `OMA.R_Erdos101_erdos_101_R9.H2` (subquadratic bound for pairwise linearly independent
four-point central planes in `ℝ³`) into three components:
1. `H1`: 3D cross-product unique plane determination implies exact star degree cap
   `3 * deg_W(v) ≤ |V| - 1` and pair-packing conservation `12 * |W| ≤ |V| * (|V| - 1)`.
2. `H2`: Iterative low-degree peeling extracts a linear-sized minimum-degree central-plane core
   `(V', W')` retaining exact 4-regularity on `W'`, `|W'| > η * |V'|^2`, and `deg_{W'}(v) ≥ η * |V'|`.
3. `H3`: Sparsity of five-plane-free, minimum-degree central-plane arrangements in `ℝ³`.
-/

namespace OMA.R_Erdos101_erdos_101_R9_H2_R4

open scoped Classical

/-- Exact star degree cap and pair-packing conservation for pairwise linearly independent
four-point central-plane arrangements in `ℝ³`. -/
def H1 : Prop :=
  ∀ V W : Finset (Fin 3 → ℝ),
    (∀ v ∈ V, v ≠ 0) →
    (∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∀ t : ℝ, u ≠ t • v) →
    (∀ w ∈ W, w ≠ 0 ∧
      (V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card = 4) →
    (∀ w1 ∈ W, ∀ w2 ∈ W, w1 ≠ w2 → ∀ t : ℝ, w1 ≠ t • w2) →
    12 * W.card ≤ V.card * (V.card - 1) ∧
    ∀ v ∈ V, 3 * (W.filter (fun w => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card ≤ V.card - 1

/-- Iterative low-degree peeling for dense four-regular central-plane arrangements in `ℝ³`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ V W : Finset (Fin 3 → ℝ), N ≤ V.card →
      (∀ v ∈ V, 3 * (W.filter (fun w => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card ≤ V.card - 1) →
      (∀ w ∈ W, (V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card = 4) →
      ε * (V.card : ℝ) ^ 2 < (W.card : ℝ) →
      ∃ V' W' : Finset (Fin 3 → ℝ), V' ⊆ V ∧ W' ⊆ W ∧
        η * (V.card : ℝ) ≤ (V'.card : ℝ) ∧
        η * (V'.card : ℝ) ^ 2 < (W'.card : ℝ) ∧
        (∀ w ∈ W', (V'.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card = 4) ∧
        (∀ v ∈ V', η * (V'.card : ℝ) ≤
          (W'.filter (fun w => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card)

/-- Sparsity of minimum-degree five-plane-free four-point central-plane arrangements in `ℝ³`. -/
def H3 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ,
    ∀ V W : Finset (Fin 3 → ℝ), N ≤ V.card →
      (∀ v ∈ V, v ≠ 0) →
      (∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∀ t : ℝ, u ≠ t • v) →
      (∀ w : Fin 3 → ℝ, w ≠ 0 →
        (V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card ≤ 4) →
      (∀ w ∈ W, w ≠ 0 ∧
        (V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card = 4) →
      (∀ w1 ∈ W, ∀ w2 ∈ W, w1 ≠ w2 → ∀ t : ℝ, w1 ≠ t • w2) →
      (∀ v ∈ V, η * (V.card : ℝ) ≤
        (W.filter (fun w => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card) →
      (W.card : ℝ) ≤ η * (V.card : ℝ) ^ 2

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R9.H2 := by
  intro h1 h2 h3 ε hε
  obtain ⟨η, hη, N1, hpeel⟩ := h2 ε hε
  obtain ⟨N2, hsparse⟩ := h3 η hη
  refine ⟨max N1 (⌈(N2 : ℝ) / η⌉₊ + 1), fun V W hN hV0 hVind hle4 hW4 hWind => ?_⟩
  by_contra hgt
  push Not at hgt
  obtain ⟨_, hstar⟩ := h1 V W hV0 hVind hW4 hWind
  have hVN1 : N1 ≤ V.card := (le_max_left _ _).trans hN
  obtain ⟨V', W', hV'V, hW'W, hV'ge, hW'gt, hW'4, hmindeg⟩ :=
    hpeel V W hVN1 hstar (fun w hw => (hW4 w hw).2) hgt
  have hV'N2 : N2 ≤ V'.card := by
    have h1' : (N2 : ℝ) / η ≤ (V.card : ℝ) := by
      have hceil : ⌈(N2 : ℝ) / η⌉₊ ≤ V.card := by
        have := (le_max_right N1 (⌈(N2 : ℝ) / η⌉₊ + 1)).trans hN
        omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    have hmul : (N2 : ℝ) ≤ η * (V.card : ℝ) := by
      have h := mul_le_mul_of_nonneg_left h1' hη.le
      have heq : η * ((N2 : ℝ) / η) = (N2 : ℝ) := by field_simp [hη.ne']
      linarith
    exact_mod_cast hmul.trans hV'ge
  have hle := hsparse V' W' hV'N2
    (fun v hv => hV0 v (hV'V hv))
    (fun u hu v hv => hVind u (hV'V hu) v (hV'V hv))
    (fun w hw0 => (Finset.card_le_card (Finset.filter_subset_filter _ hV'V)).trans (hle4 w hw0))
    (fun w hw => ⟨(hW4 w (hW'W hw)).1, hW'4 w hw⟩)
    (fun w1 hw1 w2 hw2 => hWind w1 (hW'W hw1) w2 (hW'W hw2))
    hmindeg
  linarith

end OMA.R_Erdos101_erdos_101_R9_H2_R4
