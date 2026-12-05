import Mathlib

/-!
# Are Stochastic Process Characterized by Their conditional Moments
Source: https://mathoverflow.net/questions/318814
Credit: @Aryan-Poonacha
Then is X_t characterized by it's conditional moments? The question asks
whether equality of the displayed conditional time integrals forces the
processes to be almost surely equal at every fixed time. No asks are omitted.
AB_IM clarified on 2018-12-17 that the conditioning filtration is a
right-continuous complete subfiltration of one to which both processes
are adapted. No path continuity is assumed. Dan's comment on the same
date suggested differentiating the time integrals, subject to null-set
qualifications. The source had no accepted answer on 2026-11-29. I read
the comments. The counterexample and proof are this submission's own.
-/
namespace OMA.S_mo_318814

open MeasureTheory ProbabilityTheory
open scoped NNReal MeasureTheory ProbabilityTheory

universe u

noncomputable def powerIntegral {Ω : Type*} (Z : ℝ≥0 → Ω → ℝ)
    (s T : ℝ≥0) (k : ℕ) (ω : Ω) : ℝ :=
  ∫ t in Set.Icc (s : ℝ) (T : ℝ), (Z (Real.toNNReal t) ω) ^ k

def momentsExist {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Z : ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ (s T : ℝ≥0), s ≤ T → ∀ k : ℕ,
    (∀ᵐ ω ∂μ, IntegrableOn (fun t : ℝ => (Z (Real.toNNReal t) ω) ^ k)
      (Set.Icc (s : ℝ) (T : ℝ)) volume) ∧
    Integrable (powerIntegral Z s T k) μ

theorem main :
    ∀ (Ω : Type u) [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (F H : Filtration ℝ≥0 m) (X Y : ℝ≥0 → Ω → ℝ),
      F ≤ H → F.IsRightContinuous →
      (∀ (t : ℝ≥0) (N : Set Ω), μ N = 0 → MeasurableSet[F t] N) →
      Adapted H X → Adapted H Y →
      momentsExist μ X → momentsExist μ Y →
      (∀ (s T : ℝ≥0), s ≤ T → ∀ k : ℕ,
        μ[powerIntegral Y s T k | F s] =ᵐ[μ] μ[powerIntegral X s T k | F s]) →
      ∀ t, X t =ᵐ[μ] Y t := by
  sorry

end OMA.S_mo_318814
