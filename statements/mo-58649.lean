import Mathlib
/-! # Algebraically Closed subsets and strong amalgamation
https://mathoverflow.net/questions/58649

Strong amalgamation with an unrestricted target structure, as in the stated definition.
-/
namespace OMA.S_mo_58649
open FirstOrder
universe u w
theorem main : ∀ (L : Language.{u}) (M : Type w) [L.Structure M]
    (A B C : L.Substructure M) (hB : A ≤ B) (hC : A ≤ C),
    ∃ (N : Type w) (_ : L.Structure N) (f : L.Embedding B N) (g : L.Embedding C N),
      (∀ x : A, f (A.inclusion hB x) = g (A.inclusion hC x)) ∧
      Set.range f ∩ Set.range g = Set.range (fun x : A => f (A.inclusion hB x)) := by sorry
end OMA.S_mo_58649
