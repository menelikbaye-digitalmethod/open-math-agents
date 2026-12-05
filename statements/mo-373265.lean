import Mathlib
/-! # Non-linear weak*-continuous left inverses
Source: https://mathoverflow.net/questions/373265

The asserted weak-star selection property, restricted to real Banach spaces
(which are Fréchet spaces). The biduals carry their strong topology for the
continuous linear map, and their weak-star topology for the two continuity
requirements. A disproof even of this restricted assertion disproves the
proposed property for Fréchet spaces. The order of composition is as stated
in the question, not the right-inverse variant.
-/
namespace OMA.S_mo_373265
 theorem main :
    ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (T : StrongDual ℝ (StrongDual ℝ E) →L[ℝ] StrongDual ℝ (StrongDual ℝ F)),
      Function.Surjective T →
      Continuous (fun x : WeakDual ℝ (StrongDual ℝ E) =>
        (T x : WeakDual ℝ (StrongDual ℝ F))) →
      ∃ g : WeakDual ℝ (StrongDual ℝ F) → WeakDual ℝ (StrongDual ℝ E),
        Continuous g ∧ ∀ x, g (T x) = x := by sorry
end OMA.S_mo_373265
