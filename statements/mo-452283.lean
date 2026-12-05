import Mathlib

/-!
# Convergence of the perimeter of level sets

Source: https://mathoverflow.net/questions/452283 (totallyimmersed9, 7 August 2023)
Credit: @sobrien032

Question. “Can one show that
$$
\lim_{n \to +\infty} \mathcal{H}^{n-1}(\partial \{\phi_n(x) \leq t\} )= \mathcal{H}^{n-1}(\partial \{\phi(x)\leq t\})
$$
for almost every $t \in [a,b]$?”
The post asks again, “Can this liminf be improved to a full limit?”

`main` states the affirmative convergence claim.

Conventions:
* The dimension `d` is a fixed positive integer and the separate sequence index `j` tends to
  infinity. The source uses `n` in both roles. The domain is `EuclideanSpace ℝ (Fin d)`.
* The functions are real valued. The `C¹_loc` limit is `C¹`, and the function values and first
  Fréchet derivatives converge uniformly on every compact set. In Euclidean space the
  operator norm of the difference of first derivatives is the norm of the gradient
  difference. The two separate uniform limits are equivalent to the stated uniform limit of
  the sum of errors.
* Coercivity is compactness of every closed sublevel at every real height, separately for each
  function. Both endpoints lie in the range of the limit and of every term of the sequence.
* The boundary is the topological frontier of the closed sublevel. The Hausdorff measure
  takes values in the extended nonnegative reals. Its exponent is `(d : ℝ) - 1`.
  The level quantifier uses Lebesgue measure restricted to the closed interval `[a,b]`.
* The liminf calculation in the post is the asker's attempted justification. The question asks
  for the full limit under the stated function hypotheses.
-/

namespace OMA.S_mo_452283

open Filter MeasureTheory Set
open scoped Topology ENNReal

/-- Hausdorff measure of the frontier of a closed sublevel in dimension `d`. -/
noncomputable def boundaryMeasure {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) :
    ℝ≥0∞ :=
  Measure.hausdorffMeasure ((d : ℝ) - 1) (frontier {x | f x ≤ t})

/-- The full limit of the boundary measures holds at almost every level in the interval. -/
theorem main :
    ∀ (d : ℕ), 0 < d →
    ∀ (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ)
      (a b : ℝ),
      (∀ j, ContDiff ℝ 1 (f j)) →
      ContDiff ℝ 1 g →
      (∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
        TendstoUniformlyOn f g atTop K ∧
        TendstoUniformlyOn (fun j => fderiv ℝ (f j)) (fderiv ℝ g) atTop K) →
      (∀ j M, IsCompact {x | f j x ≤ M}) →
      (∀ M, IsCompact {x | g x ≤ M}) →
      a < b →
      (a ∈ range g ∧ b ∈ range g) →
      (∀ j, a ∈ range (f j) ∧ b ∈ range (f j)) →
      ∀ᵐ t ∂(volume.restrict (Icc a b)),
        Tendsto (fun j => boundaryMeasure (f j) t) atTop (𝓝 (boundaryMeasure g t)) := by
  sorry

end OMA.S_mo_452283
