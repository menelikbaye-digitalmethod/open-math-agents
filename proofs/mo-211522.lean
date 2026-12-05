import OMAStatements.S_mo_211522
import Mathlib
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_211522.main) := by
  intro h
  let Γ : OMA.S_mo_211522.LGraph 1 :=
    { V := Unit, E := Unit, src := fun _ => (), tgt := fun _ => (), lab := fun _ => 0 }
  have hc : Γ.IsCycle [((), true)] := by
    refine ⟨by simp, by simp, by simp, List.IsChain.singleton _, ?_⟩
    rfl
  have key := h 1 0 Fin.elim0 Γ (fun i => i.elim0) {[((), true)]}
    (by intro c hc'; rw [Set.mem_singleton_iff.mp hc']; exact hc)
    (by intro e; change Unit at e; cases e; exact ⟨[((), true)], rfl, by simp⟩)
  have hl : Γ.label [((), true)] = FreeGroup.of 0 := by
    simp [OMA.S_mo_211522.LGraph.label, Γ]
  rw [Set.image_singleton, hl, Set.range_eq_empty, Subgroup.normalClosure_empty] at key
  have : FreeGroup.of (0 : Fin 1) ∈ (⊥ : Subgroup (FreeGroup (Fin 1))) := by
    rw [← key]; exact Subgroup.subset_normalClosure rfl
  exact FreeGroup.of_ne_one _ (Subgroup.mem_bot.mp this)
