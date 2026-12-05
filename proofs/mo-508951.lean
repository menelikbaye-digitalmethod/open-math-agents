import OMAStatements.S_mo_508951
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_508951.main := by
  intro X Y _ _ _ _ _ _ U V hU hV e he hi
  have iU : IsUniformInducing (Subtype.val : U → X) := ⟨rfl⟩
  have iV : IsUniformInducing (Subtype.val : V → Y) := ⟨rfl⟩
  let dU := iU.isDenseInducing hU.denseRange_val
  let dV := iV.isDenseInducing hV.denseRange_val
  let f : X → Y := dU.extend (fun x => (e x : Y))
  let g : Y → X := dV.extend (fun y => (e.symm y : X))
  have cf : Continuous f := (uniformContinuous_uniformly_extend iU hU.denseRange_val (uniformContinuous_subtype_val.comp he)).continuous
  have cg : Continuous g := (uniformContinuous_uniformly_extend iV hV.denseRange_val (uniformContinuous_subtype_val.comp hi)).continuous
  have ef (x : U) : f x = e x := dU.extend_eq (continuous_subtype_val.comp e.continuous) x
  have eg (y : V) : g y = e.symm y := dV.extend_eq (continuous_subtype_val.comp e.symm.continuous) y
  have hgf : g ∘ f = id := by
    apply hU.denseRange_val.equalizer (cg.comp cf) continuous_id
    funext a
    change g (f a.val) = a.val
    rw [ef, eg]
    simp
  have hfg : f ∘ g = id := by
    apply hV.denseRange_val.equalizer (cf.comp cg) continuous_id
    funext a
    change f (g a.val) = a.val
    rw [eg, ef]
    simp
  let H : X ≃ₜ Y := { toFun := f, invFun := g, left_inv := fun x => congrFun hgf x, right_inv := fun y => congrFun hfg y, continuous_toFun := cf, continuous_invFun := cg }
  refine ⟨H.subtype (fun x => ?_)⟩
  change x ∉ U ↔ f x ∉ V
  apply not_congr
  constructor
  · intro hx
    exact ef ⟨x,hx⟩ ▸ (e ⟨x,hx⟩).property
  · intro hy
    have hh : g (f x) = (e.symm ⟨f x,hy⟩ : X) := eg ⟨f x, hy⟩
    have hx : x = (e.symm ⟨f x,hy⟩ : X) := (congrFun hgf x).symm.trans hh
    rw [hx]
    exact (e.symm ⟨f x, hy⟩).property
