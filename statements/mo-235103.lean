import Mathlib

/-!
A continuous path that starts positive avoids zero on a closed interval if
and only if it remains positive throughout. This is the positive-start
pathwise step behind the Brownian non-hitting event in the question; no
probability or reflection-principle calculation is asserted.

Source: https://mathoverflow.net/questions/235103
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_235103

theorem main : ∀ (f : ℝ → ℝ) (a b : ℝ), a ≤ b →
    ContinuousOn f (Set.Icc a b) → 0 < f a →
    ((∀ t ∈ Set.Icc a b, f t ≠ 0) ↔ ∀ t ∈ Set.Icc a b, 0 < f t) := by sorry

end OMA.S_mo_235103