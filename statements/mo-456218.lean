import Mathlib

/-! # Interest in the size of ultrapowers in model theory
Source: https://mathoverflow.net/questions/456218

The mathematical assertion about the regular case discussed in the question. The
carrier of the ultrapower does not depend on the language of the model.
-/

universe u
namespace OMA.S_mo_456218

def ultrapowerSetoid {I M : Type u} (U : Ultrafilter I) : Setoid (I → M) where
  r := Filter.EventuallyEq (U : Filter I)
  iseqv := ⟨fun _ => Filter.EventuallyEq.rfl, fun h => h.symm, fun h k => h.trans k⟩

theorem main : ∀ (I M : Type u) [Infinite I] [Infinite M] [Countable M]
    (U : Ultrafilter I) (A : I → Set I),
    (∀ j, A j ∈ (U : Filter I)) → (∀ i, {j | i ∈ A j}.Finite) →
    Cardinal.mk (Quotient (ultrapowerSetoid (M := M) U)) = 2 ^ Cardinal.mk I := by
  sorry

end OMA.S_mo_456218
