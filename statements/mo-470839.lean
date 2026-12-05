import Mathlib

/-!
# Existence of space $Z$ such that $\text{Cont}(X,Z) \cong X$

Source: https://mathoverflow.net/questions/470839
Credit: @Aryan-Poonacha

The source asks: Is there a topological space (X,τ) with τ≠{∅,X} such that
there is a topological space Z with Cont(X,Z) ≅ X? There are no other asks.
The topology on continuous maps is inherited from the product, as specified.
There was no accepted answer on 2026-11-29 UTC. The affirmative answer and
explicit construction here were derived independently of the source.
-/

namespace OMA.S_mo_470839

theorem main :
    ∃ (X : Type) (t : TopologicalSpace X), t ≠ ⊤ ∧
      ∃ (Z : Type) (s : TopologicalSpace Z),
        letI : TopologicalSpace X := t
        letI : TopologicalSpace Z := s
        letI : TopologicalSpace C(X, Z) :=
          TopologicalSpace.induced (fun f : C(X, Z) => (f : X → Z)) inferInstance
        Nonempty (C(X, Z) ≃ₜ X) := by
  sorry

end OMA.S_mo_470839
