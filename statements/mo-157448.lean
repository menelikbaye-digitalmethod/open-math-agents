import Mathlib

/-! # Subgroups with minimal centralizers
Source: https://mathoverflow.net/questions/157448
-/

namespace OMA.S_mo_157448

theorem main : ∀ (G : Type*) [Group G],
    (⨅ H : {H : Subgroup G // Subgroup.centralizer (H : Set G) = Subgroup.center G}, H.val) =
    ⨅ w : (∀ x : {x : G // x ∉ Subgroup.center G},
      {y : G // y ∉ Subgroup.centralizer ({x.val} : Set G)}),
      Subgroup.closure (Set.range (fun x => (w x).val)) := by sorry

end OMA.S_mo_157448
