import OMAStatements.S_mo_427298
import Mathlib

open CategoryTheory TopologicalSpace

theorem OMA.solution : type_of% @OMA.S_mo_427298.main := by
  intro X Y f
  let r (U : Opens X) : Opens Y := ⟨(closure (f '' (U : Set X)ᶜ))ᶜ, isClosed_closure.isOpen_compl⟩
  have gc : GaloisConnection (Opens.map f).obj r := by
    intro V U
    constructor
    · intro h
      have hi : f '' (U : Set X)ᶜ ⊆ (V : Set Y)ᶜ := by
        rintro y ⟨x, hx, rfl⟩ hv
        exact hx (h hv)
      have hc := closure_minimal hi V.isOpen.isClosed_compl
      intro y hy hcl
      exact hc hcl hy
    · intro h x hx
      by_contra hnot
      exact (h hx) (subset_closure ⟨x, hnot, rfl⟩)
  refine ⟨gc.monotone_u.functor, fun _ => rfl, ?_⟩
  intro C inst
  exact ⟨Adjunction.whiskerLeft C gc.adjunction.op⟩
