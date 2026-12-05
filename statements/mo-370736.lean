import Mathlib

open scoped BigOperators
open Matrix Metric

namespace OMA.S_mo_370736

abbrev Point (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def distanceGraph {ι : Type*} {n : ℕ} (p : ι → Point n) (r : ℝ) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ dist (p i) (p j) = r
  symm := ⟨fun i j h => ⟨h.1.symm, by rw [dist_comm]; exact h.2⟩⟩
  loopless := ⟨fun i h => h.1 rfl⟩

def ballGraph {ι : Type*} {n : ℕ} (p : ι → Point n) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ (closedBall (p i) 1 ∩ closedBall (p j) 1).Nonempty
  symm := ⟨fun i j h => ⟨h.1.symm, by simpa [Set.inter_comm] using h.2⟩⟩
  loopless := ⟨fun i h => h.1 rfl⟩

noncomputable def scale {ι : Type*} {n : ℕ} (a : ℝ) (p : ι → Point n) (i : ι) : Point n :=
  a • p i

def smallerParts {ι : Type*} {n : ℕ} (p : ι → Point n) (D : ℝ) (m : ℕ) : Prop :=
  ∃ color : ι → Fin m, ∀ c, diam (p '' {i | color i = c}) < D

def allOnes (n : ℕ) : Square n := Matrix.of fun _ _ => 1

noncomputable def projection {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k r s : ℝ) : Square n :=
  (r - s)⁻¹ • (G.adjMatrix ℝ - s • (1 : Square n) - ((k - s) / n) • allOnes n)

def gramColumns {n : ℕ} (B : Square n) (i : Fin n) : Point n :=
  WithLp.toLp 2 (fun j => B j i)

/-- The finite diameter partition problem colors the longest pairs. Ball packing colors
the shortest pairs. Two-distance configurations make these graphs complementary, and
orthogonal projections from regular adjacency matrices give such configurations. -/
theorem main :
    (∀ (ι : Type) [Fintype ι] (n m : ℕ) (p : ι → Point n) (D : ℝ),
      0 < D → (∀ i j, dist (p i) (p j) ≤ D) →
      ((distanceGraph (scale D⁻¹ p) 1).Colorable m ↔ smallerParts p D m)) ∧
    (∀ (ι : Type) (n : ℕ) (p : ι → Point n),
      (∀ i j, i ≠ j → 2 ≤ dist (p i) (p j)) →
      (∀ i j, i ≠ j → Disjoint (ball (p i) 1) (ball (p j) 1)) ∧
      ballGraph p = distanceGraph p 2) ∧
    (∀ (ι : Type) (n : ℕ) (p : ι → Point n) (a b : ℝ), 0 < a → a < b →
      (∀ i j, i ≠ j → dist (p i) (p j) = a ∨ dist (p i) (p j) = b) →
      (∀ i j, i ≠ j → 2 ≤ dist (scale (2 / a) p i) (scale (2 / a) p j)) ∧
      ballGraph (scale (2 / a) p) = (distanceGraph p b)ᶜ) ∧
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      ∃ (p : Fin n → Point n) (a b : ℝ), 0 < a ∧ a < b ∧
        ∀ i j, i ≠ j → dist (p i) (p j) = if G.Adj i j then a else b) ∧
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k r s : ℝ),
      0 < n → r ≠ s →
      G.adjMatrix ℝ * allOnes n = k • allOnes n →
      allOnes n * G.adjMatrix ℝ = k • allOnes n →
      G.adjMatrix ℝ * G.adjMatrix ℝ =
        (r + s) • G.adjMatrix ℝ - (r * s) • (1 : Square n) +
          (((k - r) * (k - s)) / n) • allOnes n →
      let P := projection G k r s
      Pᵀ = P ∧ P * P = P ∧
      Module.finrank ℝ (Submodule.span ℝ (Set.range (fun i => P.col i))) = P.rank ∧
      ∀ i j, i ≠ j →
        dist (gramColumns P i) (gramColumns P j) ^ 2 =
          2 * (-s - (if G.Adj i j then 1 else 0)) / (r - s)) := by
  sorry

end OMA.S_mo_370736
