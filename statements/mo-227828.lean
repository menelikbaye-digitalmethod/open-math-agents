import Mathlib

/-!
The total-variation obstruction noted in the question: any probability law
supported on a countable set is mutually singular with every atomless law.
In particular, normalized sums of discrete variables remain singular with
respect to a Gaussian law, even when they converge weakly to it.

Source: https://mathoverflow.net/questions/227828
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_227828

open MeasureTheory
open scoped MeasureTheory

theorem main : ∀ (μ ν : Measure ℝ) [NullSingletonClass ν] (s : Set ℝ),
    s.Countable → μ sᶜ = 0 → μ ⟂ₘ ν := by sorry

end OMA.S_mo_227828