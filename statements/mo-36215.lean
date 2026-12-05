import Mathlib

/-!
# Exponential tails for a functional of a subcritical branching process

Source: https://mathoverflow.net/questions/36215
Credit: @Aryan-Poonacha

The author asks: Does ∑ₙ Zₙ^(1/2) then have exponential tails?
No ask is omitted. There was no accepted answer on 2026-11-29 UTC.
Louigi Addario-Berry gave the affirmative answer and a stopping-time
sketch in a comment on 2010-08-26. This Lean formalization uses a
separate exponential-moment argument.

A path records the mass at each generation. Testing the joint law of the
history and the next mass against all measurable nonnegative functions
specifies its conditional law. The product measure gives independent
Poisson counts of means s mᵢ. Both infinite sums use extended nonnegative
reals, including diverging sums.
-/

namespace OMA.S_mo_36215

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

noncomputable def counts (m : ℕ → ℝ≥0) (s : ℝ≥0) : Measure (ℕ → ℕ) :=
  Measure.infinitePi (fun i => poissonMeasure (s * m i))

noncomputable def offspring (m : ℕ → ℝ≥0) (v : ℕ → ℕ) : ℝ≥0∞ :=
  ∑' i, (m i : ℝ≥0∞) * (v i : ℝ≥0∞)

theorem main : ∀ (m : ℕ → ℝ≥0), (∀ i, 0 < m i) →
    Summable (fun i => (m i : ℝ)^2) → (∑' i, (m i : ℝ)^2) < 1/10 →
    ∀ (x : ℝ≥0), 0 < x →
    ∀ (P : Measure (ℕ → ℝ≥0)) [IsProbabilityMeasure P],
    (∀ᵐ z ∂P, z 0 = x) →
    (∀ n (F : (Fin (n+1) → ℝ≥0) → ℝ≥0∞ → ℝ≥0∞),
      Measurable (Function.uncurry F) →
      (∫⁻ z, F (fun j => z j.val) (z (n+1)) ∂P) =
        ∫⁻ z, (∫⁻ v, F (fun j => z j.val) (offspring m v) ∂counts m (z n)) ∂P) →
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ t : ℝ, 0 ≤ t →
      P {z | ENNReal.ofReal t < ∑' n, ENNReal.ofReal (Real.sqrt (z n : ℝ))} ≤
        ENNReal.ofReal (C * Real.exp (-(c*t))) := by
  sorry

end OMA.S_mo_36215
