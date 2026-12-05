import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1_H3_R2

/-!
# 4-Partite Rainbow Averaging and Common-Neighbor Extraction for `Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R1.H3.R2.H3`

We decompose `OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1_H3_R2.H3` into four distinct steps:
1. `H1`: Probabilistic 4-partite rainbow averaging (`3 * |A| ≤ 32 * |A_rainbow|`).
2. `H2`: Injective secant projection of rainbow four-point lines onto `P 0 ×ˢ P 1`.
3. `H3`: Dense bipartite Cauchy-Schwarz common-neighbor extraction.
4. `H4`: Subquadratic common-neighbor sparsity for rainbow off-component four-point lines.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1_H3_R2_H3_R3

open EuclideanGeometry MvPolynomial Finset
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

/-- Subquadratic common-neighbor sparsity for rainbow off-component four-point lines. -/
def H4 : Prop :=
  ∀ d : ℕ, ∀ κ : ℝ, 0 < κ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
      ∀ C : Finset (MvPolynomial (Fin 2) ℝ), C.card ≤ d →
        (∀ G ∈ C, Irreducible G ∧ 1 ≤ G.totalDegree ∧ G.totalDegree ≤ d) →
        (∀ p ∈ S, ∃ G ∈ C, eval (fun i => p i) G = 0) →
        ∀ P : Fin 4 → Finset ℝ²,
          (∀ i, P i ⊆ S) → (∀ i j, i ≠ j → Disjoint (P i) (P j)) →
          let E := (P 0 ×ˢ P 1).filter (fun z =>
            let L := line[ℝ, z.1, z.2]
            L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧ (∀ i, ∃ p ∈ P i, p ∈ L) ∧
            (∀ G ∈ C, ∃ p : ℝ², p ∈ L ∧ eval (fun i => p i) G ≠ 0) ∧
            ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1)
          (((P 0 ×ˢ P 0).filter (fun c => c.1 ≠ c.2 ∧
            κ * (n : ℝ) ≤ (((P 1).filter (fun t => (c.1, t) ∈ E ∧ (c.2, t) ∈ E)).card : ℝ))).card : ℝ)
            < κ * (n : ℝ) ^ 2

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1_H3_R2.H3 := by
  intro h1 h2 h3 h4 d ε hε
  obtain ⟨κ, hκ, N₃, hN₃⟩ := h3 (3 * ε / 32) (by positivity)
  obtain ⟨N₄, hN₄⟩ := h4 d κ hκ
  refine ⟨max N₃ N₄, ?_⟩
  intro n hn S hSn hnc C hCd hCir hcovC A hA
  by_contra hnot
  push Not at hnot
  have hA4 : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) := fun L hL => (hA L hL).1
  obtain ⟨P, hPS, hPdisj, hrain⟩ := h1 S A hA4
  let Ar := A.filter (fun L => ∀ i : Fin 4, ∃ p ∈ P i, p ∈ L)
  have hAr_r : (3 * ε / 32) * (n : ℝ) ^ 2 ≤ (Ar.card : ℝ) := by
    have h1r : (3 : ℝ) * (A.card : ℝ) ≤ (32 : ℝ) * (Ar.card : ℝ) := by exact_mod_cast hrain
    linarith
  have hproj : Ar.card ≤ ((P 0 ×ˢ P 1).filter (fun z => line[ℝ, z.1, z.2] ∈ Ar)).card :=
    h2 S (P 0) (P 1) Ar (hPdisj 0 1 (by decide)) (fun L hL => by
      obtain ⟨hLA, hLP⟩ := Finset.mem_filter.mp hL
      exact ⟨hA4 L hLA, hLP 0, hLP 1⟩)
  let E := (P 0 ×ˢ P 1).filter (fun z =>
    let L := line[ℝ, z.1, z.2]
    L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧ (∀ i, ∃ p ∈ P i, p ∈ L) ∧
    (∀ G ∈ C, ∃ p : ℝ², p ∈ L ∧ eval (fun i => p i) G ≠ 0) ∧
    ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1)
  have hEsub : (P 0 ×ˢ P 1).filter (fun z => line[ℝ, z.1, z.2] ∈ Ar) ⊆ E := by
    intro z hz
    obtain ⟨hzP, hzAr⟩ := Finset.mem_filter.mp hz
    obtain ⟨hzA, hzR⟩ := Finset.mem_filter.mp hzAr
    obtain ⟨h4, hoff, hax, _, _⟩ := hA _ hzA
    exact Finset.mem_filter.mpr ⟨hzP, h4, hzR, hoff, hax⟩
  have hE_lb : (3 * ε / 32) * (n : ℝ) ^ 2 ≤ (E.card : ℝ) := by
    have hle : Ar.card ≤ E.card := le_trans hproj (Finset.card_le_card hEsub)
    exact le_trans hAr_r (by exact_mod_cast hle)
  have hgood_lb := hN₃ n (P 0) (P 1) E (le_trans (le_max_left _ _) hn)
    (le_trans (Finset.card_le_card (hPS 0)) hSn)
    (le_trans (Finset.card_le_card (hPS 1)) hSn)
    (Finset.filter_subset _ _) hE_lb
  have hgood_ub := hN₄ n (le_trans (le_max_right _ _) hn) S hSn hnc C hCd hCir hcovC P hPS hPdisj
  linarith

end OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1_H3_R2_H3_R3
