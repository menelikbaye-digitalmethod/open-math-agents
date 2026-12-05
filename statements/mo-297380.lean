import Mathlib

/-!
# Positive probability that two autoregressive sample paths have the same sign

Source: https://mathoverflow.net/questions/297380
Credit: @marcusbuffett

A sufficient condition for the common innovations is that their conditional
laws given the past assign positive probability to nonnegative values and
have a uniform bound on their interval probabilities per unit length.
-/

open MeasureTheory Set

namespace OMA.S_mo_297380

def path {Ω : Type*} (ε : ℕ → Ω → ℝ) (β x : ℝ) : ℕ → Ω → ℝ
  | 0 => fun _ => x
  | n + 1 => fun ω => β * path ε β x n ω + ε (n + 1) ω

theorem main :
    ∀ {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (F : Filtration ℕ m) (ε : ℕ → Ω → ℝ),
      (∀ n, @Measurable Ω ℝ (F n) _ (ε n)) →
      Ergodic (fun z : ℕ → ℝ => fun n => z (n + 1))
        (μ.map (fun ω n => ε n ω)) →
      (∀ n (s : Set Ω), @MeasurableSet Ω (F n) s → 0 < μ s →
        0 < μ (s ∩ {ω | 0 ≤ ε (n + 1) ω})) →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ n (s : Set Ω) (a b : Ω → ℝ) (d : ℝ),
        @MeasurableSet Ω (F n) s →
          @Measurable Ω ℝ (F n) _ a → @Measurable Ω ℝ (F n) _ b →
          (∀ ω, b ω - a ω ≤ d) →
          μ (s ∩ {ω | a ω < ε (n + 1) ω ∧ ε (n + 1) ω ≤ b ω}) ≤
            ENNReal.ofReal (C * d) * μ s) →
      ∀ β x y : ℝ, 0 < β → β < 1 → 0 < x → 0 < y →
        0 < μ {ω | ∀ n, 0 < path ε β x n ω ↔ 0 < path ε β y n ω} := by
  sorry

end OMA.S_mo_297380
