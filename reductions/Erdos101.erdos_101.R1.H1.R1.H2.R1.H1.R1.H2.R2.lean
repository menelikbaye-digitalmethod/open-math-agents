import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R1

/-!
# Non-vertical secant pruning and product-curve zero density for cross-component secants

We reduce `OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R1.H2` by passing to the product curve
`Q₁ * Q₂`, pruning at most one vertical secant per external center, and deducing the linear
zero-density bound `2 * δ * |S| ≤ |S ∩ V(Q₁ * Q₂)|`.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R1_H2_R2

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Removing at most one vertical line per center retains half of the four-point curve secants. -/
def H1 : Prop :=
  ∀ τ : ℝ, 0 < τ → ∃ N : ℕ,
    ∀ S T : Finset ℝ², N ≤ S.card → T ⊆ S →
    ∀ F : MvPolynomial (Fin 2) ℝ,
      (∀ p ∈ T, ∃ A : Finset (AffineSubspace ℝ ℝ²), τ * S.card ≤ A.card ∧
        ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          2 ≤ (S.filter (fun x => x ∈ L ∧ eval (fun i => x i) F = 0)).card) →
      ∀ p ∈ T, ∃ A' : Finset (AffineSubspace ℝ ℝ²), (τ / 2) * S.card ≤ A'.card ∧
        ∀ L ∈ A', p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          2 ≤ (S.filter (fun x => x ∈ L ∧ eval (fun i => x i) F = 0)).card ∧
          (∀ x ∈ L, x ≠ p → x 0 ≠ p 0)

/-- Disjointness of curve-zero sets along distinct lines through an external center gives
`2 * δ * |S| ≤ |S ∩ V(F)|`. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ∀ S : Finset ℝ², ∀ F : MvPolynomial (Fin 2) ℝ,
      ∀ p : ℝ², eval (fun i => p i) F ≠ 0 →
      ∀ A' : Finset (AffineSubspace ℝ ℝ²), δ * S.card ≤ A'.card →
        (∀ L ∈ A', p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          2 ≤ (S.filter (fun x => x ∈ L ∧ eval (fun i => x i) F = 0)).card) →
        2 * δ * S.card ≤ (S.filter (fun x => eval (fun i => x i) F = 0)).card

/-- Cross-component matching extraction with linear zero density on `Q₁ * Q₂` and non-vertical
product-curve secants. -/
def H3 : Prop :=
  ∀ d m : ℕ, 25 ≤ m → ∀ δ : ℝ, 0 < δ → ∃ C : ℕ, 0 < C ∧ ∃ N : ℕ,
    ∀ S T : Finset ℝ², N ≤ S.card → T ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ Q₁ Q₂ : MvPolynomial (Fin 2) ℝ, Irreducible Q₁ → Irreducible Q₂ → Q₁ ≠ Q₂ →
      2 ≤ Q₁.totalDegree → 2 ≤ Q₂.totalDegree → Q₁.totalDegree + Q₂.totalDegree ≤ d →
      (∀ p ∈ T, eval (fun i => p i) Q₁ ≠ 0 ∧ eval (fun i => p i) Q₂ ≠ 0) →
      δ * S.card ≤ T.card →
      2 * δ * S.card ≤ (S.filter (fun x => eval (fun i => x i) (Q₁ * Q₂) = 0)).card →
      (∀ p ∈ T, ∃ A : Finset (AffineSubspace ℝ ℝ²), δ * S.card ≤ A.card ∧
        ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ x ∈ L ∧ y ∈ L ∧
            eval (fun i => x i) Q₁ = 0 ∧ eval (fun i => y i) Q₂ = 0) →
      (∀ p ∈ T, ∃ A' : Finset (AffineSubspace ℝ ℝ²), δ * S.card ≤ A'.card ∧
        ∀ L ∈ A', p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          2 ≤ (S.filter (fun x => x ∈ L ∧ eval (fun i => x i) (Q₁ * Q₂) = 0)).card ∧
          (∀ x ∈ L, x ≠ p → x 0 ≠ p 0)) →
      ∃ W : Finset (ℝ² × ℝ²), ∃ U ⊆ T, S.card ≤ C * U.card ∧
        W ⊆ S ×ˢ S ∧ W.card = m ∧ Set.InjOn Prod.fst (W : Set (ℝ² × ℝ²)) ∧
        Set.InjOn Prod.snd (W : Set (ℝ² × ℝ²)) ∧
        ∀ p ∈ U, ∃ q ∈ T, p ≠ q ∧ ∀ v ∈ W,
          (eval (fun i => v.1 i) Q₁ = 0 ∨ eval (fun i => v.1 i) Q₂ = 0) ∧
          (eval (fun i => v.2 i) Q₁ = 0 ∨ eval (fun i => v.2 i) Q₂ = 0) ∧
          ∃ w ∈ S, (eval (fun i => w i) Q₁ = 0 ∨ eval (fun i => w i) Q₂ = 0) ∧
            w ≠ v.1 ∧ w ≠ v.2 ∧ w ∉ line[ℝ, p, q] ∧
            w ∈ line[ℝ, p, v.1] ∧ w ∈ line[ℝ, q, v.2] ∧
            line[ℝ, p, v.1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            line[ℝ, q, v.2] ∈ linesWithPointsFor 4 (S : Set ℝ²)

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 d m hm τ hτ
  have hδ : 0 < τ / 2 := half_pos hτ
  obtain ⟨N₁, hnv⟩ := h1 τ hτ
  obtain ⟨C, hC, N₃, hmatch⟩ := h3 d m hm (τ / 2) hδ
  refine ⟨C, hC, max (max N₁ N₃) 1, ?_⟩
  intro S T hN hTS hnc Q₁ Q₂ hQ1 hQ2 hne h21 h22 hsum hout hT hrich
  have hN1 : N₁ ≤ S.card := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN3 : N₃ ≤ S.card := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hS1 : 1 ≤ S.card := le_trans (le_max_right _ _) hN
  have hrichP : ∀ p ∈ T, ∃ A : Finset (AffineSubspace ℝ ℝ²), τ * S.card ≤ A.card ∧
      ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        2 ≤ (S.filter (fun x => x ∈ L ∧ eval (fun i => x i) (Q₁ * Q₂) = 0)).card := by
    intro p hp
    obtain ⟨A, hAcard, hA⟩ := hrich p hp
    refine ⟨A, hAcard, fun L hL => ?_⟩
    obtain ⟨hpL, h4, x, hxS, y, hyS, hxy, hxL, hyL, hx1, hy2⟩ := hA L hL
    refine ⟨hpL, h4, ?_⟩
    have hsub : ({x, y} : Finset ℝ²) ⊆ S.filter (fun z => z ∈ L ∧ eval (fun i => z i) (Q₁ * Q₂) = 0) := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact Finset.mem_filter.mpr ⟨hxS, hxL, by rw [map_mul, hx1, zero_mul]⟩
      · rw [Finset.mem_singleton.mp hz']
        exact Finset.mem_filter.mpr ⟨hyS, hyL, by rw [map_mul, hy2, mul_zero]⟩
    have h2xy : 2 = ({x, y} : Finset ℝ²).card := (Finset.card_pair hxy).symm
    exact le_trans (le_of_eq h2xy) (Finset.card_le_card hsub)
  have hrich' := hnv S T hN1 hTS (Q₁ * Q₂) hrichP
  have hTpos : 0 < T.card := by
    have h0 : (0 : ℝ) < T.card := lt_of_lt_of_le (by positivity) hT
    exact_mod_cast h0
  obtain ⟨p0, hp0⟩ := Finset.card_pos.mp hTpos
  obtain ⟨A0, hA0card, hA0⟩ := hrich' p0 hp0
  have hp0nz : eval (fun i => p0 i) (Q₁ * Q₂) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero (hout p0 hp0).1 (hout p0 hp0).2
  have hZ := h2 (τ / 2) hδ S (Q₁ * Q₂) p0 hp0nz A0 hA0card
    (fun L hL => ⟨(hA0 L hL).1, (hA0 L hL).2.1, (hA0 L hL).2.2.1⟩)
  have hS0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have hT' : (τ / 2) * S.card ≤ T.card := by nlinarith
  have hrich_half : ∀ p ∈ T, ∃ A : Finset (AffineSubspace ℝ ℝ²), (τ / 2) * S.card ≤ A.card ∧
      ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ x ∈ L ∧ y ∈ L ∧
          eval (fun i => x i) Q₁ = 0 ∧ eval (fun i => y i) Q₂ = 0 := by
    intro p hp
    obtain ⟨A, hAcard, hA⟩ := hrich p hp
    exact ⟨A, by nlinarith, hA⟩
  exact hmatch S T hN3 hTS hnc Q₁ Q₂ hQ1 hQ2 hne h21 h22 hsum hout hT' hZ hrich_half hrich'

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R1_H2_R2
