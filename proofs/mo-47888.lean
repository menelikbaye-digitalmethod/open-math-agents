import OMAStatements.S_mo_47888
import Mathlib

-- Lean proof credits @koolkao (#6514) and @nerotulip90.

open OMA.S_mo_47888

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_47888.main) := by
  intro h
  refine absurd (h 1 3 one_pos (by decide) (fun x => ((x 1 : ℝ) - 2 * x 2)^3 • ![0, 1, -2])
    ?_ ![1, 0, 0] ![0, 3/4, 1/4] ?_ ?_) ?_
  · intro x y
    let a : ℝ := x 1 - 2*x 2
    let b : ℝ := y 1 - 2*y 2
    simp [Fin.sum_univ_three]
    nlinarith [sq_nonneg ((a - b) * (2 * a + b)), sq_nonneg ((a - b) * b)]
  all_goals norm_num [onSimplex, smooth, average, bump, Fin.forall_fin_succ, Fin.sum_univ_three,
    Fin.ext_iff, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
