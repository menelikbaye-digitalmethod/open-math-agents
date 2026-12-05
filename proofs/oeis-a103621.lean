import OMAStatements.S_oeis_a103621
import Mathlib

-- Chai Wah Wu proposed the recurrence. Peter Munn gave the obstruction at
-- 2^37 - 37 on OEIS A103621. Statement #21046, first disproof #26481,
-- and previous shortening #39225. The recurrence itself takes us to the witness.
open OMA.S_oeis_a103621

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a103621.main) := by
  intro h
  have shift (n : ℕ) : orbit (n + 8) = orbit n + 64 := by
    induction n with
    | zero => decide
    | succ n ih =>
      have stepEq := h.1 (n + 10) (by omega)
      simp only [show n + 10 - 9 = n + 1 by omega, show n + 10 - 1 = n + 9 by omega,
        show n + 10 - 8 = n + 2 by omega, a] at stepEq
      change orbit (n + 9) + orbit n = orbit (n + 8) + orbit (n + 1) at stepEq
      change orbit (n + 9) = orbit (n + 1) + 64
      rw [ih] at stepEq
      omega
  have block (t r : ℕ) : orbit (8 * t + r) = 64 * t + orbit r := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show 8 * (t + 1) + r = (8 * t + r) + 8 by omega, shift, ih]
      omega
  have jump (t : ℕ) : sloping (64 * t + 27) = 64 * t + 61 := by
    have left := block t 6
    have right := block t 7
    rw [show orbit 6 = 27 by decide] at left
    rw [show orbit 7 = 61 by decide] at right
    rw [← left]
    exact right
  exact (by decide : sloping 137438953435 ≠ 137438953469) (jump 2147483647)
