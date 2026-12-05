import Mathlib
/-! # Conjugate of composition in Bochner spaces
Source: https://mathoverflow.net/questions/385590

The formula holds on arbitrary real normed spaces, hence in particular on the
Bochner L² spaces in the question. No differentiability or convexity is needed.
The dual variable is a continuous linear functional. The outer supremum runs
over the effective domain in the range; the inner supremum is fiber support.
-/
namespace OMA.S_mo_385590
 theorem main :
    ∀ (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (Φ : X → Y) (ψ : Y → EReal),
      (∀ y, ψ y ≠ ⊥) → ∀ u : X →L[ℝ] ℝ,
      (⨆ f : X, ((u f : ℝ) : EReal) - ψ (Φ f)) =
      ⨆ (g : {g : Y // g ∈ Set.range Φ ∧ ψ g ≠ ⊤}),
        (⨆ (f : {f : X // Φ f = g.val}), ((u f.val : ℝ) : EReal)) - ψ g.val := by
  sorry
end OMA.S_mo_385590
