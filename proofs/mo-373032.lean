import OMAStatements.S_mo_373032
import Mathlib
open OMA.S_mo_373032
private theorem eff {K : Type} [Group K] [TopologicalSpace K] (T : Subgroup K) : StackEffective T := by
  intro X I _ U ho hc c cont coc x
  obtain ⟨k,hk⟩ := hc x
  refine ⟨U k, ho k, hk, fun _ _ _ => 1, fun i => c i k, fun _ _ => continuousOn_const, ?_, ?_, ?_⟩
  · simp
  · intro i
    exact (cont i k).mono (fun y h => ⟨h.2,h.1⟩)
  · intro i j y hy hi hj
    simpa using coc i j k y hi hj hy
private theorem discrete_connected_subsingleton {A : Type} [TopologicalSpace A] [DiscreteTopology A] [ConnectedSpace A] : Subsingleton A :=
  ⟨fun a b => isPreconnected_univ.subsingleton (Set.mem_univ a) (Set.mem_univ b)⟩
theorem OMA.solution : type_of% @OMA.S_mo_373032.main := by
  refine ⟨inferInstance, ⟨?_, ?_⟩, eff _, ?_⟩
  · refine ⟨0, ⟨{ toMulEquiv := MulEquiv.ofUnique, continuous_toFun := continuous_of_discreteTopology, continuous_invFun := continuous_of_discreteTopology }⟩⟩
  · rintro S ⟨n,⟨e⟩⟩ _
    haveI : ConnectedSpace S := e.toHomeomorph.connectedSpace_iff.mpr inferInstance
    haveI : Subsingleton S := discrete_connected_subsingleton
    intro x hx
    exact congrArg Subtype.val (Subsingleton.elim (⟨x,hx⟩ : S) 1)
  · rintro ⟨h,_⟩
    haveI := h
    haveI : Subsingleton G := discrete_connected_subsingleton
    exact (by decide : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1) (Subsingleton.elim _ _)
