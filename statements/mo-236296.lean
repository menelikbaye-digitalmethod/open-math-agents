import Mathlib

/-!
# Self-adjusting random walk

Source: https://mathoverflow.net/questions/236296
Credit: @i-kacba

The two increment laws are fixed in time, with means -α and α and common
finite variance σ². At each step the pair of increments is fresh and independent
of the past. Dependence within a pair does not change the next-state law since
only one marginal is used. The recursive laws below describe the walk with
these marginals and put X₁ at index 0. At zero we use the nonnegative branch.
We formalize the explicit conjecture on the first absolute moment.
-/

namespace OMA.S_mo_236296

open MeasureTheory ProbabilityTheory

/-- The law of the source's X_(n+1), starting at a point mass at zero. -/
noncomputable def walkLaw (μA μB : Measure ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n + 1 =>
      let μ := walkLaw μA μB n
      Measure.map (fun p : ℝ × ℝ => p.1 + p.2) ((μ.restrict (Set.Ici 0)).prod μA) +
      Measure.map (fun p : ℝ × ℝ => p.1 + p.2) ((μ.restrict (Set.Iio 0)).prod μB)

theorem main :
    ∀ (μA μB : ProbabilityMeasure ℝ) (α σ : ℝ), 0 < α → 0 ≤ σ →
      MemLp (fun x : ℝ => x) 2 (μA : Measure ℝ) →
      MemLp (fun x : ℝ => x) 2 (μB : Measure ℝ) →
      (∫ x, x ∂(μA : Measure ℝ)) = -α →
      (∫ x, x ∂(μB : Measure ℝ)) = α →
      variance (fun x : ℝ => x) (μA : Measure ℝ) = σ ^ 2 →
      variance (fun x : ℝ => x) (μB : Measure ℝ) = σ ^ 2 →
      ∀ n : ℕ, (∫ x, |x| ∂walkLaw μA μB n) ≤ (α ^ 2 + σ ^ 2) / α := by
  sorry

end OMA.S_mo_236296
