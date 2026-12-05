import OMAStatements.S_mo_244442
import Mathlib
open OMA.S_mo_244442 Topology
private inductive Target where | left | right
private instance : TopologicalSpace Target := ⊤
private def r : C(Bool,Target) := ⟨fun b => if b then .right else .left, continuous_of_discreteTopology⟩
private def contract : ContinuousMap.HomotopyEquiv Target PUnit where
  toFun := ContinuousMap.const _ PUnit.unit
  invFun := ContinuousMap.const _ Target.left
  left_inv := ⟨{ toFun := fun p => if p.1 = 0 then Target.left else p.2
                 continuous_toFun := continuous_top
                 map_zero_left := by simp
                 map_one_left := by simp }⟩
  right_inv := ⟨ContinuousMap.Homotopy.refl _⟩
set_option maxHeartbeats 800000 in
 theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_244442.main) := by
  intro h
  obtain ⟨m,n,B,Y,tB,tY,hB,hY,cB,cY,bB,bY,iB,iY,s,hs,u,v,⟨G,F,hGF⟩,hv⟩ := h Bool Target
    ⟨Bool, inferInstance, ⟨ContinuousMap.HomotopyEquiv.refl _⟩, Or.inl ⟨inferInstance,inferInstance⟩⟩
    ⟨PUnit, inferInstance, ⟨contract⟩, Or.inl ⟨inferInstance,inferInstance⟩⟩ r
  have e : Inseparable Target.left Target.right := by
    rw [inseparable_iff_forall_isOpen]; intro U hU
    have hU' : U = ∅ ∨ U = Set.univ := by exact (TopologicalSpace.isOpen_top_iff U).mp hU
    rcases hU' with rfl | rfl <;> simp
  have same := (e.map u.cod.continuous).eq
  have fixpt (b : Bool) : v.dom (u.dom b) = b := by
    let p := G.evalAt b
    have lc := (IsLocallyConstant.iff_continuous (f := (p : unitInterval → Bool))).2 p.continuous
    have hp := lc.apply_eq_of_preconnectedSpace (0 : unitInterval) 1
    have hh := p.source.symm.trans (hp.trans p.target)
    simpa [p, ContinuousMap.id_apply] using hh
  have eqs : s (u.dom false) = s (u.dom true) := (u.comm false).symm.trans (same.trans (u.comm true))
  have z := (v.comm (u.dom false)).symm.trans ((congrArg v.cod eqs).trans (v.comm (u.dom true)))
  rw [fixpt, fixpt] at z
  contradiction
