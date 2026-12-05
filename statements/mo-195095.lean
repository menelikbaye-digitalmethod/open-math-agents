import Mathlib

namespace OMA.S_mo_195095

abbrev freeProfinite (n : ℕ) : ProfiniteGrp :=
  ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of (FreeGroup (Fin n)))

def hasVirtualComplement {G : Type*} [Group G] [TopologicalSpace G] (H : Subgroup G) : Prop :=
  ∃ (U : OpenSubgroup G) (inc : H ≤ U.toSubgroup) (N : Subgroup U) (_ : N.Normal),
    IsClosed (N : Set U) ∧ Function.Bijective ((QuotientGroup.mk' N).comp (Subgroup.inclusion inc))

theorem main : ∀ (n : ℕ), 2 ≤ n → ∀ H : Subgroup (freeProfinite n),
    IsClosed (H : Set (freeProfinite n)) →
    (∃ S : Finset (freeProfinite n), (Subgroup.closure (S : Set (freeProfinite n))).topologicalClosure = H) →
    hasVirtualComplement H := by
  sorry

end OMA.S_mo_195095
