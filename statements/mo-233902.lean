import Mathlib

/-!
For a two-observation weighted location problem, the weighted absolute-error
objective is minimized at the observation with larger weight, and its minimum
is min(w,v)(y−x). This is the two-point weighted-median construction relevant
to the estimator question.

Source: https://mathoverflow.net/questions/233902
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_233902

theorem main : ∀ (x y w v t : ℝ), x ≤ y → 0 ≤ w → 0 ≤ v →
    min w v * (y-x) ≤ w*|t-x| + v*|t-y| ∧
    (v ≤ w → w*|x-x| + v*|x-y| = min w v*(y-x)) ∧
    (w ≤ v → w*|y-x| + v*|y-y| = min w v*(y-x)) := by sorry

end OMA.S_mo_233902