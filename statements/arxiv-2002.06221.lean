import Mathlib

/-! The conjecture on affine subspaces of Khintchine type for divergence
highlighted in Daniel C. Alvey, arXiv:2002.06221. -/

namespace OMA.S_arxiv_2002_06221

/-- Simultaneous approximation in the ambient coordinates. Infinitely many
positive denominators give strict sup-norm error less than the prescribed
bound, with an integer numerator for each coordinate. -/
def Approximable {d : ℕ} (ψ : ℕ+ → ℝ) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  {q : ℕ+ | ∃ p : Fin d → ℤ, ∀ i, |((q : ℕ) : ℝ) * x i - (p i : ℝ)| < ψ q}.Infinite

/-- For every positive-dimensional affine subspace and every positive
nonincreasing approximation function whose ambient-dimensional sum diverges,
almost every point of the subspace is simultaneously approximable for that
function. The exceptional set is null in the dimension of the subspace. -/
theorem main :
    ∀ (d : ℕ) (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))),
      0 < Module.finrank ℝ L.direction →
      ∀ ψ : ℕ+ → ℝ, (∀ q, 0 < ψ q) → Antitone ψ →
      ¬ Summable (fun q : ℕ+ => (ψ q) ^ d) →
      MeasureTheory.Measure.hausdorffMeasure (Module.finrank ℝ L.direction : ℝ)
        {x ∈ (L : Set (EuclideanSpace ℝ (Fin d))) | ¬ Approximable ψ x} = 0 := by
  sorry

end OMA.S_arxiv_2002_06221
