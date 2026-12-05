import Mathlib

/-!
With the Haar-wavelet amplitude written in the question, its restriction to
the unit interval has squared L² norm 1/2, not 1. This checks the stated
normalization on the two half-intervals.

Source: https://mathoverflow.net/questions/231469
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_231469

noncomputable def h (x : ℝ) : ℝ := if x ≤ 1/2 then 1/Real.sqrt 2 else -(1/Real.sqrt 2)

theorem main :
    (∫ x in (0 : ℝ)..1, (h x)^2) = 1/2 ∧
    (∫ x in (0 : ℝ)..1, (h x)^2) ≠ 1 := by sorry

end OMA.S_mo_231469