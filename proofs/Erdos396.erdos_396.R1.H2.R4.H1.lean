import OMAReductions.R_Erdos396_erdos_396_R1_H2_R4
import Mathlib

/-! In the induction step, commute the new factor next to the central binomial coefficient,
apply its recurrence, and fold the result into the product. -/

-- First proof: @Hankyone (#55240).
open Finset in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R4.H1 := by
  intro m L
  induction L with
  | zero => simp
  | succ L ih =>
    calc
      _ = 2 * (2 * (m + L) + 1) * ((m + L).descFactorial L * (m + L).centralBinom) := by
        rw [← Nat.add_assoc m L 1, Nat.succ_descFactorial_succ,
          Nat.mul_right_comm _ ((m + L).descFactorial L),
          Nat.succ_mul_centralBinom_succ]
        ring
      _ = _ := by rw [ih, pow_succ, prod_range_succ]; ring
