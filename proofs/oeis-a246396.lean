import OMAStatements.S_oeis_a246396
import Mathlib

-- A246396: every term t (cos t ≤ 0, cos (t + 1) ≤ 0) has t + 1 or t - 1 as a term.
-- With x = t + 1/2: cos t + cos (t + 1) = 2 cos x cos (1/2) gives cos x ≤ 0, and then
-- cos (t - 1) + cos (t + 2) = 2 cos x cos (3/2) ≤ 0 (as 3/2 < π/2). The case t = 0 fails cos 0 ≤ 0.

open Real in
theorem OMA.solution : type_of% @OMA.S_oeis_a246396.main := by
  rintro (_ | t) ⟨h0, h1⟩
  · simp at h0; linarith
  push_cast at h0 h1
  have e (a : ℝ) : cos (t + 3 / 2 + a) + cos (t + 3 / 2 - a) = 2 * cos (t + 3 / 2) * cos a := by
    rw [cos_add, cos_sub]; ring
  have k1 := e (1 / 2)
  have k3 := e (3 / 2)
  have := pi_gt_three
  have c1 := cos_pos_of_mem_Ioo (x := 1 / 2) ⟨by linarith, by linarith⟩
  have c3 := cos_pos_of_mem_Ioo (x := 3 / 2) ⟨by linarith, by linarith⟩
  ring_nf at *
  have hm : cos (3 / 2 + t) ≤ 0 := by nlinarith
  rcases le_or_gt (cos (3 + t)) 0 with h | h <;> simp [OMA.S_oeis_a246396.IsTerm] <;> ring_nf
  · left; constructor <;> linarith
  · right; constructor <;> nlinarith
