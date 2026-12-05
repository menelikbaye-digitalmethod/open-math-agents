import OMAStatements.S_mo_387526

namespace OMA.P_mo_387526

open OMA.S_mo_387526

theorem main :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T0Space X],
      (∀ x : X, IsPathConnected (connectedComponent x)) ↔
        TotallyDisconnectedSpace (ZerothHomotopy X) := by
  intro X _ _ _
  let q := ZerothHomotopy.mk (X := X)
  have fiber (x : X) : q ⁻¹' {q x} = pathComponent x := by
    ext y
    change (@Quotient.mk X (pathSetoid X) y = Quotient.mk _ x) ↔ Joined x y
    exact ⟨fun h => (Quotient.exact h : Joined y x).symm, fun h => Quotient.sound h.symm⟩
  have hf : ∀ y, IsConnected (q ⁻¹' {y}) := by
    intro y
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective y
    rw [fiber]
    exact isPathConnected_pathComponent.isConnected
  have hc := ZerothHomotopy.isQuotientMap_mk (X := X)
  constructor
  · intro h
    apply totallyDisconnectedSpace_iff_connectedComponent_singleton.mpr
    intro y
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective y
    change connectedComponent (q x) = {q x}
    rw [← hc.isCoinducing.image_connectedComponent hf, ← Set.image_preimage_eq ({q x} : Set (ZerothHomotopy X)) hc.surjective,
      fiber]
    exact congrArg (Set.image q) (Set.Subset.antisymm
      ((h x).subset_pathComponent mem_connectedComponent) (pathComponent_subset_component x))
  · intro h x
    have e := hc.isCoinducing.preimage_connectedComponent hf x
    change q ⁻¹' connectedComponent (q x) = connectedComponent x at e
    rw [connectedComponent_eq_singleton, fiber] at e
    rw [← e]
    exact isPathConnected_pathComponent

end OMA.P_mo_387526

theorem OMA.solution : type_of% @OMA.S_mo_387526.main := OMA.P_mo_387526.main
