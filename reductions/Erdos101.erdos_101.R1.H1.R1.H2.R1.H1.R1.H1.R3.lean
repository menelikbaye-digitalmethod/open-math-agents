import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R1

/-!
# Center-secant incidence double counting for irreducible nonlinear curves

We reduce `OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R1.H1` by aggregating center-line
incidences into a global family `I` and projecting under `NonCollinearFor 5` to a quadratic
family `Lset` of four-point secant lines to `Q`.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R1_H1_R3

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

/-- Intra-component matching extraction with an explicit quadratic secant-line family `Lset`. -/
def H3 : Prop :=
  ∀ d m : ℕ, 25 ≤ m → ∀ τ : ℝ, 0 < τ → ∃ C : ℕ, 0 < C ∧ ∃ N : ℕ,
    ∀ S T : Finset ℝ², N ≤ S.card → T ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ Q : MvPolynomial (Fin 2) ℝ, Irreducible Q → 2 ≤ Q.totalDegree → Q.totalDegree ≤ d →
      (∀ p ∈ T, eval (fun i => p i) Q ≠ 0) → τ * S.card ≤ T.card →
      (∀ p ∈ T, ∃ A : Finset (AffineSubspace ℝ ℝ²), τ * S.card ≤ A.card ∧
        ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          2 ≤ (S.filter (fun x => x ∈ L ∧ eval (fun i => x i) Q = 0)).card) →
      ∀ Lset : Finset (AffineSubspace ℝ ℝ²), (τ ^ 2 / 4) * (S.card : ℝ) ^ 2 ≤ Lset.card →
        (∀ L ∈ Lset, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          2 ≤ (S.filter (fun x => x ∈ L ∧ eval (fun i => x i) Q = 0)).card ∧
          ∃ p ∈ T, p ∈ L) →
      ∃ W : Finset (ℝ² × ℝ²), ∃ U ⊆ T, S.card ≤ C * U.card ∧
        W ⊆ S ×ˢ S ∧ W.card = m ∧ Set.InjOn Prod.fst (W : Set (ℝ² × ℝ²)) ∧
        Set.InjOn Prod.snd (W : Set (ℝ² × ℝ²)) ∧
        ∀ p ∈ U, ∃ q ∈ T, p ≠ q ∧ ∀ v ∈ W,
          eval (fun i => v.1 i) Q = 0 ∧ eval (fun i => v.2 i) Q = 0 ∧
          ∃ w ∈ S, eval (fun i => w i) Q = 0 ∧ w ≠ v.1 ∧ w ≠ v.2 ∧
            w ∉ line[ℝ, p, q] ∧ w ∈ line[ℝ, p, v.1] ∧ w ∈ line[ℝ, q, v.2] ∧
            line[ℝ, p, v.1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            line[ℝ, q, v.2] ∈ linesWithPointsFor 4 (S : Set ℝ²)

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 d m hm τ hτ
  obtain ⟨C, hC, N, hmatch⟩ := h3 d m hm τ hτ
  refine ⟨C, hC, N, ?_⟩
  intro S T hN hTS hnc Q hQirr hQ2 hQd hout hT hrich
  obtain ⟨I, hIcard, hI⟩ := h1 τ hτ S T hTS Q hT hrich
  obtain ⟨Lset, hLcard, hL⟩ := h2 (τ ^ 2) (sq_pos_of_pos hτ) S T hTS hnc Q I hIcard hI
  exact hmatch S T hN hTS hnc Q hQirr hQ2 hQd hout hT hrich Lset hLcard hL

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R1_H1_R3
