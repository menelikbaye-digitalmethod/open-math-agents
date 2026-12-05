import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R2

/-!
# Cubic Marked-Point Cherry Energy and Heavy-Marked Line Retention

Reduces `OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2.H2` into three stages:
1. `H1`: Double-counting Cauchy-Schwarz cubic cherry-energy lower bound
   `9 * n^3 ≤ s^2 * ∑_{p ∈ V} deg_G(p)^2`.
2. `H2`: High-degree marked-core extraction (`Vhi ⊆ V`, `2 * n ≤ s * |Vhi|`, every `p ∈ Vhi`
   satisfying `n ≤ s * deg_G(p)`) and heavy-marked line retention (`2 * n^2 ≤ 3 * s * |Ghi|`,
   every `L ∈ Ghi` passing through some `p ∈ Vhi`).
3. `H3`: Curve capture for separated-secant marked configurations carrying cubic cherry energy,
   a linear high-degree marked core, and a dense heavy-marked line subfamily.
-/

-- Credit: @DPS0340

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R3

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical

/-- Cubic cherry-energy lower bound via double counting and Cauchy-Schwarz. -/
def H1 : Prop :=
  ∀ s n : ℕ, 0 < s → ∀ V : Finset ℝ², V.card ≤ n →
    ∀ G : Finset (AffineSubspace ℝ ℝ²), n ^ 2 ≤ s * G.card →
      (∀ L ∈ G, 3 ≤ (V.filter (fun p => p ∈ L)).card) →
      9 * n ^ 3 ≤ s ^ 2 * ∑ p ∈ V, (G.filter (fun L => p ∈ L)).card ^ 2

/-- High-degree marked core extraction and heavy-marked line retention. -/
def H2 : Prop :=
  ∀ s n : ℕ, 0 < s → ∀ T V : Finset ℝ², V ⊆ T → T.card ≤ n →
    ∀ G : Finset (AffineSubspace ℝ ℝ²), n ^ 2 ≤ s * G.card →
      (∀ L ∈ G, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧ 3 ≤ (V.filter (fun p => p ∈ L)).card) →
      ∃ Vhi ⊆ V, ∃ Ghi ⊆ G,
        2 * n ≤ s * Vhi.card ∧
        2 * n ^ 2 ≤ 3 * s * Ghi.card ∧
        (∀ p ∈ Vhi, n ≤ s * (G.filter (fun L => p ∈ L)).card) ∧
        ∀ L ∈ Ghi, ∃ p ∈ Vhi, p ∈ L

/-- Curve capture for separated-secant marked configurations equipped with cubic cherry energy,
a linear high-degree marked core, and a dense heavy-marked line subfamily. -/
def H3 : Prop :=
  ∀ s C : ℕ, 0 < s → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ n : ℕ, N ≤ n → ∀ T V B Vhi : Finset ℝ², T.card ≤ n → B ⊆ V → V ⊆ T → Vhi ⊆ V →
      NonCollinearFor 5 (T : Set ℝ²) → B.card ^ 2 ≤ C * n →
      ∀ (W : ℝ² → Finset ℝ²) (χ : ℝ² → Fin 4 × Fin 4)
        (G Ghi : Finset (AffineSubspace ℝ ℝ²)), Ghi ⊆ G →
      n ^ 2 ≤ s * G.card →
      9 * n ^ 3 ≤ s ^ 2 * ∑ p ∈ V, (G.filter (fun L => p ∈ L)).card ^ 2 →
      2 * n ≤ s * Vhi.card →
      2 * n ^ 2 ≤ 3 * s * Ghi.card →
      (∀ p ∈ Vhi, n ≤ s * (G.filter (fun L => p ∈ L)).card) →
      (∀ L ∈ Ghi, ∃ p ∈ Vhi, p ∈ L) →
      (∀ p ∈ T, p ∉ B → W p ⊆ B ∧ (W p).card = 4 ∧
        ∃ a ∈ W p, ∃ b ∈ W p, ∃ c' ∈ W p, ∃ e ∈ W p,
          a ≠ b ∧ c' ≠ e ∧ line[ℝ,a,b] ≠ line[ℝ,c',e] ∧
          p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c',e]) →
      (∀ L ∈ G, 3 ≤ (V.filter (fun p => p ∈ L)).card) →
      (∀ L ∈ G, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
        (∀ p ∈ T, p ∈ L → p ∉ B) ∧
        (∀ p ∈ T, p ∈ L → ∀ q ∈ T, q ∈ L → p ≠ q →
          ∀ a ∈ W p, ∀ b ∈ W p, ∀ z ∈ W q, z ∉ line[ℝ,a,b]) ∧
        ∃ pts : Fin 4 ↪ ℝ², ∀ i, pts i ∈ T ∧ pts i ∈ L ∧
          ∀ j : Fin 4, ∃ a ∈ W (pts i), χ a = (i,j)) →
      ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ d ∧
        c * (n : ℝ) ≤ (V.filter (fun p => eval (fun i => p i) P = 0)).card

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2.H2 := by
  intro h1 h2 h3 s C hs
  obtain ⟨d, c, hc, N, hN⟩ := h3 s C hs
  refine ⟨d, c, hc, N, ?_⟩
  intro n hn T V B hTn hBV hVT hcap hBcard W χ G hGcard hW hGV hGprop
  have hVn : V.card ≤ n := le_trans (Finset.card_le_card hVT) hTn
  have hcherry := h1 s n hs V hVn G hGcard hGV
  obtain ⟨Vhi, hVhiV, Ghi, hGhiG, hVhicard, hGhicard, hVhideg, hGhimeet⟩ :=
    h2 s n hs T V hVT hTn G hGcard (fun L hL => ⟨(hGprop L hL).1, hGV L hL⟩)
  exact hN n hn T V B Vhi hTn hBV hVT hVhiV hcap hBcard W χ G Ghi hGhiG
    hGcard hcherry hVhicard hGhicard hVhideg hGhimeet hW hGV hGprop

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R3
