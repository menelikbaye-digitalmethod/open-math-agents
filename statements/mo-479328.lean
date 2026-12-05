import Mathlib
/-! # A global-existence obstruction for the quadratic SPDE
https://mathoverflow.net/questions/479328

On the unit periodic interval, `W t φ` is the time-integrated forcing tested against φ. The obstruction applies to every forcing with continuous constant mode, in particular space-time white noise (whose constant mode is Brownian).
-/
namespace OMA.S_mo_479328
open MeasureTheory Set
open scoped ContDiff
noncomputable def avg (f : ℝ → ℝ) := ∫ x in (0:ℝ)..1, f x

def Sol (W : ℝ → (ℝ → ℝ) → ℝ) (n : ℕ) (u : ℝ → ℝ → ℝ) : Prop :=
  Continuous (Function.uncurry u) ∧ (∀ t, Function.Periodic (u t) 1) ∧
  (∀ x, u 0 x = -(n:ℝ)) ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → Function.Periodic φ 1 →
  avg (fun x => u t x * φ x) = -(n:ℝ) * avg φ + W t φ + ∫ s in (0:ℝ)..t, avg (fun x => u s x * deriv (deriv φ) x - u s x ^ 2 * φ x)

theorem main : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (W : Ω → ℝ → (ℝ → ℝ) → ℝ), Filter.Eventually (fun w => ContinuousOn (fun t => W w t (fun _ => 1)) (Icc 0 1)) (ae P) →
  ∃ n : ℕ, ¬ Filter.Eventually (fun w => ∃ u, Sol (W w) n u) (ae P) := by sorry
end OMA.S_mo_479328
