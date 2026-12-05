import OMAStatements.S_mo_300428
import Mathlib

open OMA.S_mo_300428

theorem OMA.solution : type_of% @OMA.S_mo_300428.main := by
  intro K _ _ D
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a
    funext b
    change D (a * b) - a * D b = D a * b
    rw [D.leibniz]
    simp only [smul_eq_mul]
    ring
  · intro a
    simp [Function.comp_apply, mult, D.map_one_eq_zero]
  · intro a ha h
    apply ha
    simpa [Function.comp_apply, mult, D.map_one_eq_zero] using congrFun h 1
  · intro n _ A x
    have he : act (systemOp D A) x = (fun i => D (x i)) - A.mulVec x := by
      funext i
      unfold act systemOp
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, mult, Matrix.mulVec, dotProduct]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb
        simp [hb]
      · simp
    rw [he, sub_eq_zero]
