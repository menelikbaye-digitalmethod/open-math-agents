import OMAStatements.S_oeis_a386538
import Mathlib.Tactic.NormNum

/-!
Shorter proof by Riccardo Trezzi with OpenAI Codex.
Felix Huber posed the conjecture. The accepted proof and radius seven witness
are credited to eliayousf, and the statement to jatin6.
The two area equalities are replaced by one strict comparison.
-/

open OMA.S_oeis_a386538

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a386538.main) := by
  intro h
  let v : List Point :=
    [(-6, -3), (-3, -6), (3, -6), (5, -5), (7, -1), (7, 1),
     (6, 4), (4, 6), (1, 7), (-1, 7), (-3, 6), (-6, 3)]
  have hi : ¬ area2 v ≤ area2 (centered 7) := by decide +kernel
  apply hi
  apply h 7 (1/4) (1/8) v
  intro p hp
  simp [v] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
