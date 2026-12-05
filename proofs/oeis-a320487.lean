import OMAStatements.S_oeis_a320487
import Mathlib

/-!
Disproof of the conjecture in OEIS A320487 (that every start reaches 0 or 1).

Starting from 91 the map is periodic with period 5:
91 -> 182 -> 364 -> 728 -> 1456 -> 2912 -> 91 (delete the two 2's).
So every iterate of 91 lies in {91, 182, 364, 728, 1456}, which contains neither 0 nor 1.
This is the cycle found by Giovanni Resta (A323835, Feb 04 2019).
-/


open OMA.S_oeis_a320487

theorem cyc : step 91 = 182 ∧ step 182 = 364 ∧ step 364 = 728 ∧ step 728 = 1456 ∧
    step 1456 = 91 := by
  decide +kernel

theorem orbit (k : ℕ) :
    step^[k] 91 = 91 ∨ step^[k] 91 = 182 ∨ step^[k] 91 = 364 ∨ step^[k] 91 = 728 ∨
      step^[k] 91 = 1456 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := cyc
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h | h | h | h <;> rw [h] <;> simp [h1, h2, h3, h4, h5]


theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a320487.main) := by
  intro h
  obtain ⟨k, hk⟩ := h 91
  rcases orbit k with e | e | e | e | e <;> rw [e] at hk <;> omega
