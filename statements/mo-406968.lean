import Mathlib

/-! # Weak compactness is to trees as [?] is to lattices?
Source: https://mathoverflow.net/questions/406968
-/

namespace OMA.S_mo_406968

universe u

/-- The partition characterization of weak compactness, using colors on ordered
representatives of unordered pairs of ordinals below the cardinal. -/
def WeaklyCompact (κ : Cardinal.{u}) : Prop :=
  κ.IsInaccessible ∧
    ∀ c : κ.ord.ToType → κ.ord.ToType → Bool,
      ∃ H : Set κ.ord.ToType, Cardinal.mk H = κ ∧
        ∃ b : Bool, ∀ i ∈ H, ∀ j ∈ H, i < j → c i j = b

/-- At a weakly compact cardinal, the absence of large chains and large
antichains bounds the size of a poset, in particular of a lattice. The
antichain test cannot simply be omitted even for distributive lattices. -/
theorem main :
    (∀ (κ : Cardinal.{u}), WeaklyCompact κ →
      ∀ (L : Type u) [PartialOrder L], Cardinal.mk L ≤ κ →
        (∀ C : Set L, IsChain (· ≤ ·) C → Cardinal.mk C < κ) →
        (∀ A : Set L, IsAntichain (· ≤ ·) A → Cardinal.mk A < κ) →
        Cardinal.mk L < κ) ∧
    (∀ (κ : Cardinal.{u}), κ.IsInaccessible →
      ∃ (L : Type u) (_ : DistribLattice L), Cardinal.mk L = κ ∧
        ∀ C : Set L, IsChain (· ≤ ·) C → Cardinal.mk C < κ) := by
  sorry

end OMA.S_mo_406968
