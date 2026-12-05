import Mathlib

/-!
# The spectrum of an exchangeable Gaussian bipartite adjacency model

Source: https://mathoverflow.net/questions/269642
Credit: @romechenko

This is the Gaussian proxy for the bipartite model in the source
discussion. The covariance of two entries depends on whether they
share their row or column. Double centering gives the same law as
double centering an independent Gaussian array, with a variance
computed from the four covariance types. Removing the row and
column effects changes the adjacency spectral CDF by at most
four divided by the total number of vertices. The fixed symmetric
adjacency blocks within the two parts may be arbitrary.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace OMA.S_mo_269642

abbrev Block (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ

local instance matrixMeasurable (m n : ℕ) : MeasurableSpace (Block m n) :=
  inferInstanceAs (MeasurableSpace (Fin m → Fin n → ℝ))

def vectorize {m n : ℕ} (X : Block m n) : EuclideanSpace ℝ (Fin m × Fin n) :=
  WithLp.toLp 2 (fun ij => X ij.1 ij.2)

noncomputable def doubleCenter {m n : ℕ} (X : Block m n) : Block m n :=
  fun i j =>
    X i j - (∑ l, X i l) / (n : ℝ) - (∑ k, X k j) / (m : ℝ) +
      (∑ k, ∑ l, X k l) / ((m : ℝ) * (n : ℝ))

noncomputable def independentLaw (m n : ℕ) (v : ℝ) : Measure (Block m n) :=
  Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin n => gaussianReal 0 v.toNNReal

def adjacency {m n : ℕ} (C : Block m m) (D : Block n n) (X : Block m n) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  Matrix.fromBlocks C X X.transpose D

noncomputable def spectralCDF {m n : ℕ} (C : Block m m) (D : Block n n)
    (X : Block m n) (t : ℝ) : ℝ := by
  classical
  exact (((adjacency C D X).charpoly.roots.filter fun a => a ≤ t).card : ℝ) / ((m : ℝ) + n)

theorem main :
    (∀ (m n : ℕ) (μ : Measure (Block m n)) [IsProbabilityMeasure μ],
      2 ≤ m → 2 ≤ n → IsGaussian (μ.map vectorize) →
      ∀ mean variance sameRow sameColumn disjoint : ℝ,
        (∀ i j, (∫ X, X i j ∂μ) = mean) →
        (∀ (i k : Fin m) (j l : Fin n),
          covariance (fun X => X i j) (fun X => X k l) μ =
            if i = k then (if j = l then variance else sameRow)
            else (if j = l then sameColumn else disjoint)) →
        let τ := variance - sameRow - sameColumn + disjoint
        0 ≤ τ ∧ μ.map doubleCenter = (independentLaw m n τ).map doubleCenter) ∧
    (∀ (m n : ℕ) (X : Block m n), 2 ≤ m → 2 ≤ n →
      (X - doubleCenter X).rank ≤ 2 ∧
      ∀ (C : Block m m) (D : Block n n), C.transpose = C → D.transpose = D →
        ∀ t : ℝ, |spectralCDF C D X t - spectralCDF C D (doubleCenter X) t| ≤
          4 / ((m : ℝ) + n)) := by
  sorry

end OMA.S_mo_269642
