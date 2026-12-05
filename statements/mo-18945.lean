import Mathlib

/-! Source: https://mathoverflow.net/questions/18945 -/

namespace OMA.S_mo_18945

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

/-- The empty-pullback test for étale monomorphisms characterizes preirreducibility of schemes. -/
theorem main : ∀ S : Scheme,
    PreirreducibleSpace S ↔
      ∀ (A B : Scheme) (f : A ⟶ S) (g : B ⟶ S) [Etale f] [Mono f] [Etale g] [Mono g],
        Nonempty (IsInitial (pullback f g)) ↔ Nonempty (IsInitial A) ∨ Nonempty (IsInitial B) := by sorry

end OMA.S_mo_18945
