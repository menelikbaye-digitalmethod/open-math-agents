import Mathlib

/-!
# Quantitative Skorokhod embedding

Source: https://mathoverflow.net/questions/420813 (Dor, 21 April 2022)
Credit: @sobrien032

> More precisely, suppose that there is a coupling of $X$ and $N\sim N(0,1)$ such that almost surely $|X-N|\le \epsilon $.  Can you find in this case a stopping time $\tau $ such that $X=B_{\tau }$ and also $Var(\tau )\le C \epsilon ^4$?

`main` states that one nonnegative constant, independent of the law of `X` and of
`ε`, gives the requested variance bound.

The variables `X` and `N` are on a common probability space for the given coupling.
The surrounding paragraph supplies the assumptions that `X` is centered and square
integrable. The standard normal law is `gaussianReal 0 1`, with the second parameter
denoting variance. The distance bound is almost sure, with `ε ≥ 0`, including the
exactly Gaussian case. The numerical variance bound is the precise version of the
preceding informal question about closeness to time one.

The embedding is in law, the usual meaning of Skorokhod embedding for a prescribed
distribution. The Brownian motion may be constructed on another probability space.
It is Brownian relative to its filtration, so the filtration may contain extra
randomness while remaining independent of every future increment from the current
time. The process has the standard Brownian finite-dimensional laws and almost
surely continuous paths through Mathlib's `IsBrownianReal`.

The stopping time is finite almost surely. Its real duration is square integrable
so that the real-valued variance expresses finite variance. The value assigned to
the real duration at infinity has no effect on the bound or the stopped law.
-/

namespace OMA.S_mo_420813

open MeasureTheory ProbabilityTheory
open scoped NNReal

universe u v

/-- Standard real Brownian motion relative to a filtration. -/
structure FilteredBrownian {Ω : Type v} {m : MeasurableSpace Ω} (P : Measure Ω)
    (F : Filtration ℝ≥0 m) (B : ℝ≥0 → Ω → ℝ) : Prop where
  brownian : IsBrownianReal B P
  adapted : StronglyAdapted F B
  indep_increment : ∀ s t : ℝ≥0, s ≤ t →
    Indep (MeasurableSpace.comap (B t - B s) (inferInstance : MeasurableSpace ℝ)) (F s) P

/-- Nonnegative real duration of an almost surely finite stopping time. -/
def duration {Ω : Type v} (τ : Ω → WithTop ℝ≥0) (ω : Ω) : ℝ :=
  ((τ ω).untopD 0 : ℝ≥0)

/-- The quantitative Skorokhod embedding assertion. -/
theorem main :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (Ω : Type u) [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X N : Ω → ℝ) (ε : ℝ), 0 ≤ ε →
        MemLp X 2 P → (∫ ω, X ω ∂P) = 0 →
        HasLaw N (gaussianReal 0 1) P →
        (∀ᵐ ω ∂P, |X ω - N ω| ≤ ε) →
        ∃ (Ω' : Type v) (m' : MeasurableSpace Ω') (Q : Measure Ω')
          (_ : IsProbabilityMeasure Q) (F : Filtration ℝ≥0 m')
          (B : ℝ≥0 → Ω' → ℝ) (τ : Ω' → WithTop ℝ≥0),
          FilteredBrownian Q F B ∧ IsStoppingTime F τ ∧
          (∀ᵐ ω ∂Q, τ ω ≠ ⊤) ∧ MemLp (duration τ) 2 Q ∧
          HasLaw (stoppedValue B τ) (Measure.map X P) Q ∧
          variance (duration τ) Q ≤ C * ε ^ 4 := by
  sorry

end OMA.S_mo_420813
