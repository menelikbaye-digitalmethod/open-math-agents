import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.Basic

namespace OMA.S_arxiv_2601_10584

def disk : Set ℂ := Metric.ball 0 1

/-- Taylor coefficients at the origin of a holomorphic function on the disk. -/
noncomputable def coefficient (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  iteratedDeriv n f 0 / (n.factorial : ℂ)

/-- The Zalcman coefficient inequality and its equality condition,
equations (1) and (2) in Krushkal. -/
theorem main :
    ∀ f : ℂ → ℂ,
      AnalyticOnNhd ℂ f disk → Set.InjOn f disk →
      f 0 = 0 → deriv f 0 = 1 →
      ∀ n : ℕ, 3 ≤ n →
        let value := ‖coefficient f n ^ 2 - coefficient f (2 * n - 1)‖
        let bound : ℝ := ((n : ℝ) - 1) ^ 2
        value ≤ bound ∧
          (value = bound →
            ∃ u : ℂ, ‖u‖ = 1 ∧ Set.EqOn f (fun z => z / (1 - u * z) ^ 2) disk) := by
  sorry

end OMA.S_arxiv_2601_10584
