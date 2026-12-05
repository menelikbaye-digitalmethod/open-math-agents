import OMAStatements.S_mo_30421
import Mathlib
open OMA.S_mo_30421 TensorProduct
theorem OMA.solution : type_of% @OMA.S_mo_30421.main := by
  classical
  intro K _ base G V _ _ _ _ _ ρ _ hc x
  obtain ⟨T,hfin,ht,hx⟩ := base V x
  let P := fun g : G => T.map (ρ g).toLinearMap
  let S := ⨆ g, P g
  have inc (g : G) : P g ≤ S := le_iSup P g
  have mem (g : G) (y : T) : ρ g (y : V) ∈ S := inc g ⟨y,y.property,rfl⟩
  let f (g : G) : T →ₗ[K] S := ((ρ g).toLinearMap.comp T.subtype).codRestrict S (mem g)
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · apply Module.Finite.of_fg
    apply Submodule.fg_iSup
    intro g
    exact (Module.Finite.iff_fg.mp hfin).map _
  · intro y hy
    change y ∈ (LinearMap.range (TensorProduct.map S.subtype S.subtype)).comap (Coalgebra.comul (R := K))
    apply (iSup_le (fun g => ?_) : S ≤ _) hy
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨w,hw⟩ := ht z hz
    refine ⟨TensorProduct.map (f g) (f g) w, ?_⟩
    change _ = Coalgebra.comul (R := K) (ρ g z)
    rw [hc, ← hw, TensorProduct.map_map, TensorProduct.map_map]
    rfl
  · intro g y hy
    change y ∈ S.comap (ρ g).toLinearMap
    apply (iSup_le (fun h => ?_) : S ≤ _) hy
    rintro _ ⟨z,hz,rfl⟩
    simpa [map_mul] using mem (g*h) ⟨z,hz⟩
  · simpa using mem 1 ⟨x,hx⟩
