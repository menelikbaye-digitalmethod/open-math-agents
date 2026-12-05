import OMAReductions.R_oeis_a289740_R1
import Mathlib

-- Step oeis-a289740.R1.H1: hypothesis H1 of reduction oeis-a289740.R1
-- Credit: @rubencampanacho

open OMA.S_oeis_a289740

private def sixthPowers31 : Finset (ZMod 31) := {0, 1, 2, 4, 8, 16}

private lemma mem_sixthPowers31 (a : ZMod 31) : a ^ 6 ∈ sixthPowers31 := by
  revert a; decide

private lemma no_sum_three_eq_15 :
    ∀ x ∈ sixthPowers31, ∀ y ∈ sixthPowers31, ∀ z ∈ sixthPowers31,
      x + y + z ≠ (15 : ZMod 31) := by
  decide

theorem OMA.solution : OMA.R_oeis_a289740_R1.H1 := by
  refine ⟨by norm_num, 15, ?_⟩
  rintro ⟨a, b, c, h⟩
  exact no_sum_three_eq_15 (a ^ 6) (mem_sixthPowers31 a) (b ^ 6) (mem_sixthPowers31 b)
    (c ^ 6) (mem_sixthPowers31 c) h
