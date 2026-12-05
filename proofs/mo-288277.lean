import OMAStatements.S_mo_288277
import Mathlib
open OMA.S_mo_288277
theorem OMA.solution : type_of% @OMA.S_mo_288277.main := by
  intro I L _ _ _ L' _ _ R' R p hp hR
  have h : relations I R' ≤ (relations I R).comap p := by
    apply (AddSubgroup.closure_le _).2
    intro y hy
    change p y ∈ relations I R
    apply AddSubgroup.subset_closure
    rcases hy with hy | ⟨i,x,rfl⟩
    · exact Or.inl (hR hy)
    · exact Or.inr ⟨i, p x, by rw [map_sub, hp]⟩
  refine ⟨QuotientAddGroup.map _ _ p h, fun _ => rfl, ?_⟩
  intro v hv
  apply AddMonoidHom.ext
  intro q
  exact QuotientAddGroup.induction_on q hv
