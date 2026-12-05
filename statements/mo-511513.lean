import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Basic

/-!
# Ratio limit for a centered integer random walk under logarithmic time shifts

Source: https://mathoverflow.net/questions/511513 (Leonard Euler)
Credit: @OriRune

The variables are indexed from zero rather than one. The shift is the number
of steps removed, and the support condition is the one specified in the post.
There is no assumption of finite variance.
-/

namespace OMA.S_mo_511513

open Filter MeasureTheory ProbabilityTheory

def HasSpanOne (support : Set ℤ) : Prop :=
  ∀ a b : ℤ, 1 < a → ∃ z ∈ support, ¬ a ∣ (z - b)

def walk {Ω : Type} (X : ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) : ℤ :=
  ∑ i ∈ Finset.range n, X i ω

theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P],
      ∀ X : ℕ → Ω → ℤ,
        (∀ i, Measurable (X i)) →
        iIndepFun X P →
        (∀ i, Measure.map (X i) P = Measure.map (X 0) P) →
        Integrable (fun ω => (X 0 ω : ℝ)) P →
        (∫ ω, (X 0 ω : ℝ) ∂P) = 0 →
        HasSpanOne {z | 0 < P {ω | X 0 ω = z}} →
        ∀ (s : ℕ → ℕ) (z : ℕ → ℤ),
          (∃ C : ℝ, ∀ᶠ n : ℕ in atTop, (s n : ℝ) ≤ C * Real.log (n : ℝ)) →
          (∃ B : ℤ, ∀ᶠ n : ℕ in atTop, |z n| ≤ B) →
          Tendsto (fun n =>
            (P {ω | walk X (n - s n) ω = -z n}).toReal /
              (P {ω | walk X n ω = 0}).toReal) atTop (nhds 1) := by
  sorry

end OMA.S_mo_511513
