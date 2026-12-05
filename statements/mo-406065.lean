import Mathlib

/-!
# Conditions replacing compactness

Source: https://mathoverflow.net/questions/406065
Credit: @marcusbuffett

A relatively compact image of the self-map is an alternative to weak
compactness of the entire closed convex domain. The conclusion is the
existence of a minimal member of the family of nonempty closed convex
invariant subsets in the question.
-/

open Set

namespace OMA.S_mo_406065

universe u

def invariantMember {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) (T : E → E) (K : Set E) : Prop :=
  K ⊆ C ∧ K.Nonempty ∧ IsClosed K ∧ Convex ℝ K ∧ MapsTo T K K

theorem main :
    ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (C : Set E) (T : E → E), C.Nonempty → IsClosed C → Convex ℝ C →
      ContinuousOn T C → MapsTo T C C → TotallyBounded (T '' C) →
      ∃ K : Set E, Minimal (invariantMember C T) K := by
  sorry

end OMA.S_mo_406065
