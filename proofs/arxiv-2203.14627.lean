import OMAStatements.S_arxiv_2203_14627
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_14627.main := by
  intro m n r
  ext v
  simp only [Set.mem_setOf_eq, Set.mem_range]
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨fun i => a i.succ, ?_⟩
    rw [Fin.sum_univ_succ] at ha
    congr 1
    rw [Fin.sum_univ_succ]
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    have h0 : a 0 = 1 - ∑ i : Fin m, a i.succ := by linarith
    rw [h0, sub_smul, one_smul]
    abel
  · rintro ⟨w, rfl⟩
    refine ⟨Fin.cons (1 - ∑ i, w i) w, ?_, ?_⟩
    · rw [Fin.sum_univ_succ]
      simp
    · congr 1
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, smul_sub, Finset.sum_sub_distrib,
        ← Finset.sum_smul, sub_smul, one_smul]
      abel
