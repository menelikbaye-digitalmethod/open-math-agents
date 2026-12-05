import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R4

/-!
# High-degree core and algebraic quadruple extraction

Reduce the four-strip separated inverse curve problem
`OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R4.H2` by pruning `A` to a
high-degree subset `A'` and replacing `AffineSubspace` lines with explicit
algebraic collinear quadruples `Q` satisfying two-point uniqueness.

1. `H1`: extract a linear-size subset `A' ⊆ A` and a dense family `Q` of
   separated collinear quadruples such that every point of `A'` lies in at
   least `(δ / 2) * S.card` quadruples of `Q`, collinearity is expressed by
   vanishing cross-products, and any two distinct indices uniquely determine
   a quadruple in `Q`.
2. `H2`: solve the inverse curve problem for such high-degree algebraic
   quadruple systems.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R4_H2_R3

open EuclideanGeometry MvPolynomial Finset
open scoped Classical

/-- Prune `A` to points of high line degree and replace `AffineSubspace` lines
with separated algebraic collinear quadruples satisfying two-point uniqueness. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ (S A : Finset ℝ²) (D : Finset (AffineSubspace ℝ ℝ²))
    (pt : AffineSubspace ℝ ℝ² → Fin 4 → ℝ²),
    A ⊆ S → δ * (S.card : ℝ)^2 ≤ D.card →
    (∀ L ∈ D, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    (∀ L ∈ D, ∀ i, pt L i ∈ S ∧ pt L i ∈ L) → (∀ L ∈ D, pt L 0 ∈ A) →
    (∀ i j, i ≠ j → (∀ L ∈ D, ∀ M ∈ D, pt L i 0 < pt M j 0) ∨
      (∀ L ∈ D, ∀ M ∈ D, pt L j 0 < pt M i 0)) →
    ∃ A' ⊆ A, ∃ Q : Finset (Fin 4 → ℝ²),
      (δ / 2) * S.card ≤ A'.card ∧ (δ / 2) * (S.card : ℝ)^2 ≤ Q.card ∧
      (∀ q ∈ Q, q 0 ∈ A' ∧ ∀ i, q i ∈ S) ∧
      (∀ p ∈ A', (δ / 2) * S.card ≤ (Q.filter (fun q => q 0 = p)).card) ∧
      (∀ q ∈ Q, (q 1 0 - q 0 0) * (q 2 1 - q 0 1) = (q 2 0 - q 0 0) * (q 1 1 - q 0 1) ∧
        (q 1 0 - q 0 0) * (q 3 1 - q 0 1) = (q 3 0 - q 0 0) * (q 1 1 - q 0 1)) ∧
      (∀ q ∈ Q, ∀ r ∈ Q, ∀ i j, i ≠ j → q i = r i → q j = r j → q = r) ∧
      (∀ i j, i ≠ j → (∀ q ∈ Q, ∀ r ∈ Q, q i 0 < r j 0) ∨
        (∀ q ∈ Q, ∀ r ∈ Q, r j 0 < q i 0))

/-- Inverse curve capture for separated algebraic collinear quadruples where
every point of `A` has linear size and linear degree in `Q`. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ (S A : Finset ℝ²) (Q : Finset (Fin 4 → ℝ²)), N ≤ S.card → A ⊆ S →
      NonCollinearFor 5 (S : Set ℝ²) →
      δ * S.card ≤ A.card → δ * (S.card : ℝ)^2 ≤ Q.card →
      (∀ q ∈ Q, q 0 ∈ A ∧ ∀ i, q i ∈ S) →
      (∀ p ∈ A, δ * S.card ≤ (Q.filter (fun q => q 0 = p)).card) →
      (∀ q ∈ Q, (q 1 0 - q 0 0) * (q 2 1 - q 0 1) = (q 2 0 - q 0 0) * (q 1 1 - q 0 1) ∧
        (q 1 0 - q 0 0) * (q 3 1 - q 0 1) = (q 3 0 - q 0 0) * (q 1 1 - q 0 1)) →
      (∀ q ∈ Q, ∀ r ∈ Q, ∀ i j, i ≠ j → q i = r i → q j = r j → q = r) →
      (∀ i j, i ≠ j → (∀ q ∈ Q, ∀ r ∈ Q, q i 0 < r j 0) ∨
        (∀ q ∈ Q, ∀ r ∈ Q, r j 0 < q i 0)) →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        c * S.card ≤ (A.filter (fun p => eval (fun i => p i) F = 0)).card

/-- Reduce `R4.H2` to dense-fiber algebraic quadruple curve capture. -/
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R4.H2 := by
  intro extract capture δ hδ
  obtain ⟨d, c, hc, N, hcap⟩ := capture (δ / 2) (half_pos hδ)
  refine ⟨d, c, hc, N, ?_⟩
  intro S A D pt hN hAS hnc hD hL hpt hA hsep
  obtain ⟨A', hA'sub, Q, hA'card, hQcard, hQmem, hQdeg, hQcol, hQuniq, hQsep⟩ :=
    extract δ hδ S A D pt hAS hD hL hpt hA hsep
  obtain ⟨F, hFne, hFdeg, hFcnt⟩ :=
    hcap S A' Q hN (hA'sub.trans hAS) hnc hA'card hQcard hQmem hQdeg hQcol hQuniq hQsep
  refine ⟨F, hFne, hFdeg, hFcnt.trans ?_⟩
  exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hA'sub)

end OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R4_H2_R3
