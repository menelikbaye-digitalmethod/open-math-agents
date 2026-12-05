import OMAStatements.S_mo_506614
import Mathlib
open OMA.S_mo_506614

theorem OMA.solution : type_of% @OMA.S_mo_506614.main := by
  classical
  rintro ⟨k,R,inst,z,h⟩
  let s : Set Cell := {c | deg c = k}
  have hz : z ∈ Set.range (incl s) := by
    refine ⟨fun c => z ⟨c.val, Set.mem_univ _, c.property.2⟩, ?_⟩
    funext c
    have hc : c.val ∈ s := c.property.2
    simp [incl,hc]
  obtain ⟨y,hy⟩ := (h s).2 hz
  by_cases hk : k = 1
  · have he := congrFun (congrArg Prod.snd hy) (⟨Cell.sphere, by simp [deg]⟩ : {c : Cell // c ∈ (Set.univ : Set Cell) ∧ deg c = 2})
    simp [aIncl,incl,x,s,deg,hk] at he
  · have he := congrFun (congrArg Prod.fst hy) (⟨Cell.circle, by simp [deg]⟩ : {c : Cell // c ∈ (Set.univ : Set Cell) ∧ deg c = 1})
    simp [aIncl,incl,x,s,deg,Ne.symm hk] at he
