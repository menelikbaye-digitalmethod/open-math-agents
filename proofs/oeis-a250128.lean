import OMAStatements.S_oeis_a250128
import Mathlib

/-!
AI-assisted (Claude). Credit @timlantin.

Proof of Barker's recurrence for A250128 from Zimmer's counting table.
Writing G n for the geometric sum of the history through time n, one has
a (n+3) = firstRow (n+3) + 3 a (n+1) + 9 G n and G (n+1) = a (n+1) + 2 G n.
Since firstRow doubles from index 3 on, a (n+4) - 2 a (n+3) telescopes to
3 a (n+2) + 3 a (n+1). The case n = 0 is a direct evaluation.
-/

namespace OMA.P250128

open OMA.S_oeis_a250128

theorem hist_succ (n : Nat) : history (n + 1) = a (n + 1) :: history n := by
  simp [a, history]

theorem a_step (n : Nat) :
    a (n + 3) = firstRow (n + 3) + 3 * a (n + 1) + 9 * geometricSum (history n) := by
  have h : a (n + 3) = firstRow (n + 3) + 3 * weightedRows (history (n + 2)).tail := by
    simp [a, history]
  rw [h, hist_succ (n + 1), List.tail_cons, hist_succ n, weightedRows]
  ring

theorem rec_succ (m : Nat) :
    a (m + 4) = 2 * a (m + 3) + 3 * a (m + 2) + 3 * a (m + 1) := by
  have h4 := a_step (m + 1)
  have h3 := a_step m
  have hF : firstRow (m + 4) = 2 * firstRow (m + 3) := by
    rw [firstRow]
  have hG : geometricSum (history (m + 1)) = a (m + 1) + 2 * geometricSum (history m) := by
    rw [hist_succ m, geometricSum]
  have e : m + 1 + 3 = m + 4 := rfl
  have e2 : m + 1 + 1 = m + 2 := rfl
  rw [e, e2, hF, hG] at h4
  omega

end OMA.P250128

theorem OMA.solution : type_of% @OMA.S_oeis_a250128.main := by
  intro n
  cases n with
  | zero => decide
  | succ m => exact OMA.P250128.rec_succ m
