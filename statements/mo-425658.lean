import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# A Sudakov-type lower bound for Gaussian projection quadratic forms

Source: https://mathoverflow.net/questions/425658
Credit: @OriRune

Use Euclidean operator norm for the packing metric. Quantifying over every positive
separation and every nonempty separated subfamily expresses the packing supremum.
-/

namespace OMA.S_mo_425658

open MeasureTheory ProbabilityTheory

abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

noncomputable def quadratic {n : ℕ} (P : Mat n) (x : Vec n) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) P x‖ ^ 2

noncomputable def maxQuadratic {n : ℕ} (P : Finset (Mat n)) (hP : P.Nonempty)
    (x : Vec n) : ℝ :=
  P.sup' hP (fun A => quadratic A x)

theorem main :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n s : ℕ) (P : Finset (Mat n)) (hP : P.Nonempty),
        (∀ A ∈ P, A.transpose = A ∧ A * A = A ∧ A.rank = s) →
        ∀ (δ : ℝ), 0 < δ →
          ∀ T : Finset (Mat n), T ⊆ P → T.Nonempty →
            (∀ A ∈ T, ∀ B ∈ T, A ≠ B → δ ≤ ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (A - B)‖) →
            (s : ℝ) + C * δ ^ 2 * Real.log (T.card : ℝ) ≤
              ∫ x, maxQuadratic P hP x ∂(stdGaussian (Vec n)) := by
  sorry

end OMA.S_mo_425658
