import Mathlib

/-!
# Total variation estimate for a bounded linear functional derivative

Yuewen Hou, Yun Li, and Longjie Xie,
*Asymptotic limit of fully coupled multi-scale non-linear stochastic system:
the non-autonomous approximation method*, inequality (1.28).
https://arxiv.org/abs/2412.13430

The linear functional derivative enters through its mixture integral formula (1.27).
The estimate bounds differences of the functional on probability measures of finite
second moment by the derivative supremum times the full total variation of their difference.
-/

namespace OMA.S_arxiv_2412_13430

open MeasureTheory Set

def HasSecondMoment {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsProbabilityMeasure μ ∧ (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂μ) < ⊤

noncomputable def mix {X : Type*} [MeasurableSpace X] (t : ℝ) (μ ν : Measure X) : Measure X :=
  ENNReal.ofReal t • μ + ENNReal.ofReal (1 - t) • ν

noncomputable def signedIntegral {X : Type*} [MeasurableSpace X]
    (σ : SignedMeasure X) (f : X → ℝ) : ℝ :=
  σ.integral f (ContinuousLinearMap.mul ℝ ℝ)

noncomputable def signedDiff {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    (hμ : HasSecondMoment μ) (hν : HasSecondMoment ν) : SignedMeasure (EuclideanSpace ℝ (Fin d)) :=
  letI := hμ.1
  letI := hν.1
  μ.toSignedMeasure - ν.toSignedMeasure

def derivativeNorms {d : ℕ} (D : Measure (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ) :
    Set ℝ :=
  {v | ∃ μ, HasSecondMoment μ ∧ ∃ x, v = |D μ x|}

theorem main :
    ∀ (d : ℕ) (f : Measure (EuclideanSpace ℝ (Fin d)) → ℝ)
      (D : Measure (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ),
      BddAbove (derivativeNorms D) →
      (∀ μ ν (hμ : HasSecondMoment μ) (hν : HasSecondMoment ν),
        f μ - f ν = ∫ t in (0 : ℝ)..1, signedIntegral (signedDiff μ ν hμ hν)
          (D (mix t μ ν))) →
      ∀ μ ν (hμ : HasSecondMoment μ) (hν : HasSecondMoment ν),
        |f μ - f ν| ≤ sSup (derivativeNorms D) *
          (signedDiff μ ν hμ hν).totalVariation.real univ := by
  sorry

end OMA.S_arxiv_2412_13430
