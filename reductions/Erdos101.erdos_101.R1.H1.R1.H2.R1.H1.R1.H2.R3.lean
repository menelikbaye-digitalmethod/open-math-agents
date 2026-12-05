import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R1

/-!
# Center-secant incidence double counting for cross-component secants

We reduce `OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R1.H2` by aggregating center-line
incidences on `Q₁ * Q₂` and projecting under `NonCollinearFor 5` to a quadratic family `Lset`
of four-point secants to `Q₁ * Q₂`.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R1_H2_R3

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Aggregating per-center four-point curve secants yields at least `τ ^ 2 * |S| ^ 2`
center-line incidences. -/
def H1 : Prop :=
  ∀ τ : ℝ, 0 < τ →
    ∀ S T : Finset ℝ², T ⊆ S →
    ∀ F : MvPolynomial (Fin 2) ℝ,
      τ * S.card ≤ T.card →
      (∀ p ∈ T, ∃ A : Finset (AffineSubspace ℝ ℝ²), τ * S.card ≤ A.card ∧
        ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          2 ≤ (S.filter (fun x => x ∈ L ∧ eval (fun i => x i) F = 0)).card) →
      ∃ I : Finset (ℝ² × AffineSubspace ℝ ℝ²),
        τ ^ 2 * (S.card : ℝ) ^ 2 ≤ I.card ∧
        ∀ e ∈ I, e.1 ∈ T ∧ e.1 ∈ e.2 ∧ e.2 ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          2 ≤ (S.filter (fun x => x ∈ e.2 ∧ eval (fun i => x i) F = 0)).card

/-- Under `NonCollinearFor 5`, projecting a dense center-line incidence set `I` gives at least
`(δ / 4) * |S| ^ 2` distinct four-point curve secants. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ∀ S T : Finset ℝ², T ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ F : MvPolynomial (Fin 2) ℝ,
    ∀ I : Finset (ℝ² × AffineSubspace ℝ ℝ²),
      δ * (S.card : ℝ) ^ 2 ≤ I.card →
      (∀ e ∈ I, e.1 ∈ T ∧ e.1 ∈ e.2 ∧ e.2 ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        2 ≤ (S.filter (fun x => x ∈ e.2 ∧ eval (fun i => x i) F = 0)).card) →
      ∃ Lset : Finset (AffineSubspace ℝ ℝ²),
        (δ / 4) * (S.card : ℝ) ^ 2 ≤ Lset.card ∧
        ∀ L ∈ Lset, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          2 ≤ (S.filter (fun x => x ∈ L ∧ eval (fun i => x i) F = 0)).card ∧
          ∃ p ∈ T, p ∈ L

/-- Cross-component matching extraction with an explicit quadratic family `Lset` of four-point
secants to `Q₁ * Q₂`. -/
def H3 : Prop :=
  ∀ d m : ℕ, 25 ≤ m → ∀ τ : ℝ, 0 < τ → ∃ C : ℕ, 0 < C ∧ ∃ N : ℕ,
    ∀ S T : Finset ℝ², N ≤ S.card → T ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ Q₁ Q₂ : MvPolynomial (Fin 2) ℝ, Irreducible Q₁ → Irreducible Q₂ → Q₁ ≠ Q₂ →
      2 ≤ Q₁.totalDegree → 2 ≤ Q₂.totalDegree → Q₁.totalDegree + Q₂.totalDegree ≤ d →
      (∀ p ∈ T, eval (fun i => p i) Q₁ ≠ 0 ∧ eval (fun i => p i) Q₂ ≠ 0) →
      τ * S.card ≤ T.card →
      (∀ p ∈ T, ∃ A : Finset (AffineSubspace ℝ ℝ²), τ * S.card ≤ A.card ∧
        ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ x ∈ L ∧ y ∈ L ∧
            eval (fun i => x i) Q₁ = 0 ∧ eval (fun i => y i) Q₂ = 0) →
      ∀ Lset : Finset (AffineSubspace ℝ ℝ²), (τ ^ 2 / 4) * (S.card : ℝ) ^ 2 ≤ Lset.card →
        (∀ L ∈ Lset, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          2 ≤ (S.filter (fun x => x ∈ L ∧ eval (fun i => x i) (Q₁ * Q₂) = 0)).card ∧
          ∃ p ∈ T, p ∈ L) →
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
  obtain ⟨C, hC, N, hmatch⟩ := h3 d m hm τ hτ
  refine ⟨C, hC, N, ?_⟩
  intro S T hN hTS hnc Q₁ Q₂ hQ1 hQ2 hne h21 h22 hsum hout hT hrich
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
  obtain ⟨I, hIcard, hI⟩ := h1 τ hτ S T hTS (Q₁ * Q₂) hT hrichP
  obtain ⟨Lset, hLcard, hL⟩ := h2 (τ ^ 2) (sq_pos_of_pos hτ) S T hTS hnc (Q₁ * Q₂) I hIcard hI
  exact hmatch S T hN hTS hnc Q₁ Q₂ hQ1 hQ2 hne h21 h22 hsum hout hT hrich Lset hLcard hL

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R1_H2_R3
