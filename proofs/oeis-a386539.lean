import OMAStatements.S_oeis_a386539
import Mathlib.Tactic.NormNum

/-!
Shorter proof prepared by Riccardo Trezzi with OpenAI Codex.
Felix Huber posed the conjecture. jatin6 previously published the same
unequal axis witness in the companion to PR 41438. The accepted registry
proof by eliayousf used the equal axis witness in PR 45789.
This proof combines the two area calculations into one strict comparison.
-/

open OMA.S_oeis_a386539

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a386539.main) := by
  intro h
  let v : List Point :=
    [(-3, -1), (-2, -2), (3, -2), (4, -1),
     (4, 1), (2, 3), (-1, 3), (-3, 1)]
  have hi : ¬ area2 v ≤ area2 (centered 4 3) := by decide +kernel
  apply hi
  apply h 4 3 (by decide) (by decide) (1/2) (1/4) v
  intro p hp
  simp [v] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
