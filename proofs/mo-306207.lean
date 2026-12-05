import OMAStatements.S_mo_306207
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306207.main) := by
  intro h
  have key := h 2 1 (⊤ : SimpleGraph (Fin 2)) (SimpleGraph.IsRegularOfDegree.top) 4 (by norm_num)
  have hc : OMA.S_mo_306207.cycleCount (⊤ : SimpleGraph (Fin 2)) 4 = 0 := by
    unfold OMA.S_mo_306207.cycleCount
    apply Finset.sum_eq_zero
    intro v _
    convert Set.ncard_empty (SimpleGraph.Walk (⊤ : SimpleGraph (Fin 2)) v v)
    apply Set.eq_empty_of_forall_notMem
    rintro w ⟨hw, hl⟩
    have h1 := hw.support_nodup.length_le_card
    rw [List.length_tail, SimpleGraph.Walk.length_support, hl] at h1
    simp at h1
  rw [hc] at key
  have ht : Matrix.trace ((⊤ : SimpleGraph (Fin 2)).adjMatrix ℤ ^ 4) = 2 := by
    decide
  rw [ht] at key
  norm_num at key
