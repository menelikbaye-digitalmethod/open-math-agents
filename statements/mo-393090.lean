import Mathlib

/-!
# A boundary crossing for a translated interval
The question asks whether a fixed point must meet the image of the boundary
when a compact set moves away under a homotopy. Here K is a real interval
[a,b] and the homotopy translates by a continuous function f(t), starting
at zero. If x starts in K but is outside its final translate, then x meets
one of the two translated endpoints at some time in [0,1].

Source: https://mathoverflow.net/questions/393090
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_393090

theorem main : ∀ (f : ℝ → ℝ) (a b x : ℝ),
    ContinuousOn f (Set.Icc 0 1) → f 0 = 0 → a ≤ x → x ≤ b →
    (x < a+f 1 ∨ b+f 1 < x) →
    ∃ t ∈ Set.Icc 0 1, x = a+f t ∨ x = b+f t := by sorry

end OMA.S_mo_393090