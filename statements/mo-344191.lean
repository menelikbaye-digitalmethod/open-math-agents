import Mathlib

/-!
# Slepian's Lemma for Range?

Source: https://mathoverflow.net/questions/344191 (Steven Pav, 20 October 2019)
Credit: @sobrien032

After imposing zero means, equal marginal variances and ordered off-diagonal covariances,
the question asks:

> Is there something like Slepian's Lemma which would imply that
> $$
> \mathcal{P}\left(R(\vec{x}) \ge t\right) \ge
> \mathcal{P}\left(R(\vec{y}) \ge t\right)?
> $$

`main` states the displayed tail inequality in the edited question.

Conventions:
* `n` is a positive natural number, as required for the maximum and minimum to exist.
  The real coordinates are indexed by `Fin n`. The range is the maximum minus the minimum
  of the finite set of coordinate values. Repeated values leave the extrema unchanged.
* The vectors are represented by their laws on `EuclideanSpace ℝ (Fin n)`.
  `IsGaussian` expresses multivariate Gaussianity and permits singular covariance,
  as in the perfectly correlated example discussed in the question's comments. Each
  coordinate has integral zero. The comparison depends only on the individual vector
  laws, so a choice of coupling is immaterial. The strict counterexample at
  `t = 1 / 64` persists after adding sufficiently small independent Gaussian noise
  with the same variance to each coordinate of each vector.
* The diagonal and off-diagonal hypotheses use Mathlib's coordinate covariance.
  For these centered Gaussian marginals, equality of variances is equivalent to
  equality of the marginal laws.
* The event uses the edited weak inequality at every real threshold `t`.
  The formulation records the inequality itself. The comparison with Slepian's lemma
  is motivation, and the parenthetical expected-range observation is an aside.
-/

namespace OMA.S_mo_344191

open MeasureTheory ProbabilityTheory

/-- Maximum coordinate minus minimum coordinate in positive dimension. -/
noncomputable def coordinateRange {n : ℕ} (hn : 0 < n) (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let values := Finset.univ.image (fun i : Fin n => z i)
  have hvalues : values.Nonempty := ⟨z ⟨0, hn⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  values.max' hvalues - values.min' hvalues

/-- The proposed comparison of the upper tails of the two ranges. -/
theorem main : ∀ (n : ℕ) (hn : 0 < n) (μ ν : Measure (EuclideanSpace ℝ (Fin n))),
    IsGaussian μ → IsGaussian ν →
    (∀ i : Fin n, (∫ z, z i ∂μ) = 0) →
    (∀ i : Fin n, (∫ z, z i ∂ν) = 0) →
    (∀ i : Fin n, covariance (fun z => z i) (fun z => z i) μ =
       covariance (fun z => z i) (fun z => z i) ν) →
    (∀ i j : Fin n, i ≠ j → covariance (fun z => z i) (fun z => z j) μ ≤
       covariance (fun z => z i) (fun z => z j) ν) →
    ∀ t : ℝ, ν {z | t ≤ coordinateRange hn z} ≤ μ {z | t ≤ coordinateRange hn z} := by
  sorry

end OMA.S_mo_344191
