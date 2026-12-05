import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R1

/-!
# Non-vertical secant pruning and curve-zero density for irreducible nonlinear curves

We reduce `OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R1.H1` by removing at most one vertical
secant line through each external center and deducing `2 * δ * |S| ≤ |S ∩ V(Q)|` via disjointness
of zero sets along distinct lines through a center.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R1_H1_R2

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

/-- Intra-component matching extraction from non-vertical secants with linear curve-zero density. -/
def H3 : Prop :=
  ∀ d m : ℕ, 25 ≤ m → ∀ δ : ℝ, 0 < δ → ∃ C : ℕ, 0 < C ∧ ∃ N : ℕ,
    ∀ S T : Finset ℝ², N ≤ S.card → T ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ Q : MvPolynomial (Fin 2) ℝ, Irreducible Q → 2 ≤ Q.totalDegree → Q.totalDegree ≤ d →
      (∀ p ∈ T, eval (fun i => p i) Q ≠ 0) → δ * S.card ≤ T.card →
      2 * δ * S.card ≤ (S.filter (fun x => eval (fun i => x i) Q = 0)).card →
      (∀ p ∈ T, ∃ A' : Finset (AffineSubspace ℝ ℝ²), δ * S.card ≤ A'.card ∧
        ∀ L ∈ A', p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          2 ≤ (S.filter (fun x => x ∈ L ∧ eval (fun i => x i) Q = 0)).card ∧
          (∀ x ∈ L, x ≠ p → x 0 ≠ p 0)) →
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
  have hδ : 0 < τ / 2 := half_pos hτ
  obtain ⟨N₁, hnv⟩ := h1 τ hτ
  obtain ⟨C, hC, N₃, hmatch⟩ := h3 d m hm (τ / 2) hδ
  refine ⟨C, hC, max (max N₁ N₃) 1, ?_⟩
  intro S T hN hTS hnc Q hQirr hQ2 hQd hout hT hrich
  have hN1 : N₁ ≤ S.card := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN3 : N₃ ≤ S.card := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hS1 : 1 ≤ S.card := le_trans (le_max_right _ _) hN
  have hrich' := hnv S T hN1 hTS Q hrich
  have hTpos : 0 < T.card := by
    have h0 : (0 : ℝ) < T.card := lt_of_lt_of_le (by positivity) hT
    exact_mod_cast h0
  obtain ⟨p0, hp0⟩ := Finset.card_pos.mp hTpos
  obtain ⟨A0, hA0card, hA0⟩ := hrich' p0 hp0
  have hZ := h2 (τ / 2) hδ S Q p0 (hout p0 hp0) A0 hA0card
    (fun L hL => ⟨(hA0 L hL).1, (hA0 L hL).2.1, (hA0 L hL).2.2.1⟩)
  have hT' : (τ / 2) * S.card ≤ T.card := by
    have hS0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    nlinarith
  exact hmatch S T hN3 hTS hnc Q hQirr hQ2 hQd hout hT' hZ hrich'

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R1_H1_R2
