import Mathlib

/-!
# Inverting a cross-ratio by swapping two points
The question states that permutations of four points can transform a
cross-ratio into its reciprocal. With the convention below, swapping the
first two points does so, provided the displayed denominator factors are
nonzero. This is stated for rational points.

Source: https://mathoverflow.net/questions/280908
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_280908

def cr (a b c d : ℚ) : ℚ := ((a-c)*(b-d))/((a-d)*(b-c))

theorem main : ∀ a b c d : ℚ, a ≠ c → b ≠ d → a ≠ d → b ≠ c →
    cr a b c d * cr b a c d = 1 := by sorry

end OMA.S_mo_280908