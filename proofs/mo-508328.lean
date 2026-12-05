import OMAStatements.S_mo_508328
import Mathlib

open OMA.S_mo_508328
universe u

private theorem respects {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {r s : Ray G} (h : DRel G r s) : DRel H (rayMap e r) (rayMap e s) := by
  obtain ⟨p, h₁, h₂⟩ := h
  refine ⟨p, ?_, ?_⟩
  · intro n
    obtain ⟨m, w, hw⟩ := h₁ n
    exact ⟨m, w.map e.toHom, le_trans (SimpleGraph.Walk.length_map e.toHom w).le hw⟩
  · intro n
    obtain ⟨m, w, hw⟩ := h₂ n
    exact ⟨m, w.map e.toHom, le_trans (SimpleGraph.Walk.length_map e.toHom w).le hw⟩

private def push {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : DFiber G → DFiber H := Quot.map (rayMap e) (fun {_ _} h => respects e h)

private theorem contPush {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : Continuous (push e) := by
  letI : TopologicalSpace V := ⊥
  letI : TopologicalSpace W := ⊥
  letI : DiscreteTopology V := ⟨rfl⟩
  have he : Continuous (e : V → W) := continuous_of_discreteTopology
  have hr : Continuous (rayMap e) := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro n
    exact he.comp ((continuous_apply n).comp continuous_subtype_val)
  apply continuous_coinduced_dom.mpr
  exact (continuous_coinduced_rng (f := project H) (t := rayTop H)).comp hr

private theorem undo {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (x : DFiber G) : push e.symm (push e x) = x := by
  induction x using Quot.ind with
  | _ r =>
    change project G (rayMap e.symm (rayMap e r)) = project G r
    congr 1
    apply Subtype.ext
    funext n
    exact e.symm_apply_apply _

theorem OMA.solution : type_of% @OMA.S_mo_508328.main := by
  constructor
  · intro V G
    constructor
    · constructor
      · intro r
        refine ⟨0, ?_, ?_⟩ <;> intro n <;> exact ⟨n, .nil, by simp⟩
      · intro r s h
        obtain ⟨p, h₁, h₂⟩ := h
        exact ⟨p, h₂, h₁⟩
      · intro r s t hrs hst
        obtain ⟨p, hp, hp'⟩ := hrs
        obtain ⟨q, hq, hq'⟩ := hst
        refine ⟨p + q, ?_, ?_⟩
        · intro n
          obtain ⟨m,w,hw⟩ := hp n
          obtain ⟨k,v,hv⟩ := hq m
          exact ⟨k,w.append v,by simpa using Nat.add_le_add hw hv⟩
        · intro n
          obtain ⟨m,w,hw⟩ := hq' n
          obtain ⟨k,v,hv⟩ := hp' m
          exact ⟨k,w.append v,by simpa [Nat.add_comm] using Nat.add_le_add hw hv⟩
    · intro Y tY f
      exact continuous_coinduced_dom
  · intro V W G H e
    exact ⟨⟨⟨push e, push e.symm, undo e, undo e.symm⟩, contPush e, contPush e.symm⟩, fun _ => rfl⟩
