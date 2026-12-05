import Mathlib

/-!
# Categorical description of dense homomorphisms of topological algebras

Source: https://mathoverflow.net/questions/225408
Credit: @marcusbuffett

For topological unital associative algebras with separately continuous
multiplication, a continuous homomorphism has dense image precisely when
every closed subobject through which it factors is the whole target.
Here closed subobjects are represented by inclusions of closed subalgebras.
-/

namespace OMA.S_mo_225408

theorem main :
    ∀ (R A B : Type) [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
      [TopologicalSpace A] [TopologicalSpace B]
      [IsSemitopologicalSemiring A] [IsSemitopologicalSemiring B]
      (f : A →A[R] B),
      DenseRange f ↔
        ∀ (S : Subalgebra R B), IsClosed (S : Set B) →
          (∃ g : A →A[R] S, S.valA.comp g = f) → S = ⊤ := by
  sorry

end OMA.S_mo_225408
