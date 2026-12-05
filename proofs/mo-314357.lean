import OMAStatements.S_mo_314357
import Mathlib
open OMA.S_mo_314357

theorem OMA.solution : type_of% @OMA.S_mo_314357.main := by
  intro B X V _ _ _ _ _ _ h a ha o w hw
  let f : C(X,X) := ContinuousMap.mk (a o) (a o).continuous_toFun
  let g : C(X,X) := ContinuousMap.mk (a o).symm (a o).symm.continuous_toFun
  have fg : f.comp g = ContinuousMap.id X := by ext x; simp [f,g]
  have gf : g.comp f = ContinuousMap.id X := by ext x; simp [f,g]
  let e : V ≃ₗ[ℂ] V := LinearEquiv.ofLinear (h.act f) (h.act g) (by rw [← h.comp, gf, h.ident]) (by rw [← h.comp, fg, h.ident])
  refine ⟨e, rfl, ?_, ?_⟩
  · intro t
    let p := PathConnectedSpace.somePath t o
    have hh : ContinuousMap.Homotopic (ContinuousMap.mk (a t) (a t).continuous_toFun) f := by
      refine ⟨{ toFun := fun q => a (p q.1) q.2, continuous_toFun := ha.comp ((p.continuous.comp continuous_fst).prodMk continuous_snd), map_zero_left := ?_, map_one_left := ?_ }⟩
      · intro x; simp [p]
      · intro x; simp [p,f]
    rw [h.hom _ _ hh, Submodule.map_span, Set.image_singleton]
    rfl
  · intro hi
    apply LinearEquiv.toLinearMap_injective
    change h.act (ContinuousMap.mk (a o) (a o).continuous_toFun) = LinearMap.id
    rw [hi]; exact h.ident
