import Mathlib

/-! Model structures on groupoids — https://mathoverflow.net/questions/342800 -/

namespace OMA.S_mo_342800

/-- A necessary coproduct axiom for a model category of Lie groupoids, with the
usual second-countable object manifolds. A copy of the terminal Lie groupoid
maps into a Lie groupoid by choosing an object. Its proposed real-indexed
coproduct must in particular allow every family of maps to the discrete
 two-point unit Lie groupoid to extend to a smooth functor. Even continuity of
 its object map would suffice for the obstruction. -/
theorem main : ¬ ∃ (M : Type) (t : TopologicalSpace M),
    ∃ (_ : @SecondCountableTopology M t) (ι : ℝ → M),
      ∀ b : ℝ → Bool, ∃ f : M → Bool,
        @Continuous M Bool t ⊥ f ∧ f ∘ ι = b := by sorry

end OMA.S_mo_342800
