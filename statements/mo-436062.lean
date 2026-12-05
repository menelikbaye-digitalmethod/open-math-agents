import Mathlib

/-!
Closure of the part of a subsemigroup of a product lying over a set
in its first projection.
Source: https://mathoverflow.net/questions/436062
-/

open Set

namespace OMA.S_mo_436062

theorem main :
    ∀ (T : Type) (_ : TopologicalSpace T) (_ : AddSemigroup T)
      [SeparatelyContinuousAdd T] (S : AddSubsemigroup T) (e : T),
      e + e = e → e ∉ S → e ∈ closure (S : Set T) →
      ∀ (E : AddSubsemigroup (T × T)), E ≤ S.prod S →
        (e, e) ∈ closure (E : Set (T × T)) →
        ∀ A : Set T, A ⊆ Prod.fst '' (E : Set (T × T)) → e ∈ closure A →
          (e, e) ∈ closure ((A ×ˢ (S : Set T)) ∩ (E : Set (T × T))) := by sorry

end OMA.S_mo_436062
