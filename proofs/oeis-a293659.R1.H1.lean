import OMAReductions.R_oeis_a293659_R1

-- Step oeis-a293659.R1.H1: hypothesis H1 of reduction oeis-a293659.R1
-- Credit: @derdennis123
-- H1 := 211 ∈ {n : ℕ | IsCircularPrime n ∧ ¬ HasEqualDigits n}

open OMA.S_oeis_a293659

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a293659_R1.H1 := by
  show IsCircularPrime 211 ∧ ¬ HasEqualDigits 211
  constructor
  · intro k
    have hlen : (Nat.digits 6 211).length = 3 := by decide
    rw [← List.rotate_mod, hlen]
    have hm : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hm with h | h | h <;> rw [h] <;> decide
  · intro h
    have h15 : (1 : ℕ) = 5 := h 1 (by decide) 5 (by decide)
    omega
