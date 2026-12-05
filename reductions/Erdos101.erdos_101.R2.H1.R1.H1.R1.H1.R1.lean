import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1

/-!
# Non-vertical four-point line extraction for first-balanced marked triple lifting

We reduce `OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1.H1` by eliminating vertical four-point lines:

1. `H1` (vertical-line elimination): since distinct vertical four-point lines are pairwise
   disjoint on `S` and each carries four points of `S`, at most `|S| / 4` four-point lines
   are vertical, leaving a dense finite family `A` of non-vertical four-point lines.
2. `H2` (first-balanced triple extraction from non-vertical four-point lines): any dense
   family `A` of non-vertical four-point lines yields a dense first-balanced marked-triple
   system `(T, a, b)`.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R1

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

/-- Any planar point set with quadratically many four-point lines admits a quadratic-size
finite family of non-vertical four-point lines. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    δ * (S.card : ℝ) ^ 2 ≤ (linesWithPointsFor 4 (S : Set ℝ²)).ncard →
    ∃ A : Finset (AffineSubspace ℝ ℝ²), (δ / 2) * (S.card : ℝ) ^ 2 ≤ A.card ∧
      ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0

/-- First-balanced marked triple extraction from a quadratic family of non-vertical four-point
lines. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²), δ * (S.card : ℝ) ^ 2 ≤ A.card →
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0) →
      ∃ T : Finset (S × S × S), ∃ a b : (S × S × S) → ℝˣ, (ExplicitDisjoint T ∧
        (T : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ∧
        (∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
          line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) ∧
        (∃ c : ℝ² → Fin 3, ∀ e ∈ T, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) ∧
        (∀ e ∈ T, (a e : ℝ) + (b e : ℝ) = 1 ∧
          (e.2.2 : ℝ²) = (a e : ℝ) • (e.1 : ℝ²) + (b e : ℝ) • (e.2.1 : ℝ²))) ∧
        ρ * (S.card : ℝ) ^ 2 ≤ T.card ∧ (∀ x i j, Relation.EqvGen (fun p q : ℝ² × ℝˣ =>
          ∃ e ∈ T, (e.2.2 : ℝ²) = p.1 ∧ (e.1 : ℝ²) = q.1 ∧ a e = q.2 / p.2)
          (x, i) (x, j) → i = j)

/-- Reducing first-balanced marked-triple extraction to non-vertical four-point lines. -/
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1.H1 := by
  intro h1 h2 δ hδ
  obtain ⟨N₁, hN₁⟩ := h1 δ hδ
  obtain ⟨ρ, hρ, N₂, hN₂⟩ := h2 (δ / 2) (by linarith)
  refine ⟨ρ, hρ, max N₁ N₂, ?_⟩
  intro S hN hcap hlines
  obtain ⟨A, hAcard, hAprop⟩ := hN₁ S ((le_max_left N₁ N₂).trans hN) hcap hlines
  exact hN₂ S ((le_max_right N₁ N₂).trans hN) hcap A hAcard hAprop

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R1
