import Mathlib

/-! # Is a parametric family which is universally consistent for multiple quantiles impossible?

Source: https://mathoverflow.net/questions/93174

We work with CDFs: a monotone C¹ function with limits 0 and 1 is the CDF of a law with continuous density. For the model we only need continuous dependence of each CDF evaluation on the parameter (in particular weakly continuous parametrization suffices). We prove a stronger obstruction than failure of the pseudo-true fit: for some truth not even one parameter matches the prescribed quantiles. The truth has strictly increasing CDF, so each true quantile is unique. Even allowing any solution of the model CDF level equation does not help.
-/
namespace OMA.S_mo_93174
open Filter Topology

def IsDensityCDF (F : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 F ∧ Monotone F ∧ Tendsto F atBot (𝓝 0) ∧ Tendsto F atTop (𝓝 1)

theorem main : ∀ (k d : ℕ) (_ : 0 < k) (_ : 0 < d) (q : Fin k → ℝ),
    (∀ j, q j ∈ Set.Ioo 0 1) →
    ∀ (K : Set (Fin d → ℝ)), K.Nonempty → IsCompact K →
    ∀ (F : K → ℝ → ℝ), (∀ t, IsDensityCDF (F t)) →
    (∀ x, Continuous (fun t => F t x)) →
    ∃ T : ℝ → ℝ, IsDensityCDF T ∧ StrictMono T ∧
      ∃ x : Fin k → ℝ, (∀ j, T (x j) = q j) ∧
        ¬ ∃ t, ∀ j, F t (x j) = q j := by sorry
end OMA.S_mo_93174
