import OMAStatements.S_oeis_a035485

-- Reduction oeis-a035485.R1 of A035485: Card on top of deck at n-th stage of R. K. Guy's shuffling problem.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Split: the conjecture for every card up to 53 (finite, proved here by kernel computation) and the residual
-- claim for cards above 53. The cut is at the computable boundary of the first-occurrence data A035490: every
-- first occurrence stage for cards <= 53 is at most 30452 (card 43), while card 54 first appears only at stage
-- 252992198, far beyond kernel evaluation.

namespace OMA.R_oeis_a035485_R1

open OMA.S_oeis_a035485

/-- The finite part: each of the cards `1, ..., 53` appears on top after some stage. -/
def H1 : Prop := ∀ c : ℕ, 1 ≤ c → c ≤ 53 → ∃ n : ℕ, top n = c

/-- The residual part: every card above 53 appears on top after some stage. -/
def H2 : Prop := ∀ c : ℕ, 53 < c → ∃ n : ℕ, top n = c

/-- Witness stage for each card `1, ..., 53` (the first occurrence, OEIS A035490; card 1 is on top at stage 0).
Every equality `top n = c` is discharged by kernel evaluation of the deck recursion. -/
lemma h1_finite : H1 := by
  intro c h1 h53
  refine ⟨([0,1,2,8,5,4,78,37,6,11,28,12,349,13,383,10,18,16,29,17,33,210,14,133,32,60,19,106,57,20,48,26,21,35,97,217,25,22,13932,863,205,54,30452,306,2591,40,44,39,49,38,51,47,30] : List ℕ).getD (c - 1) 0, ?_⟩
  interval_cases c <;> decide +kernel

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a035485.main := by
  intro h1 h2 c hc
  by_cases h : c ≤ 53
  · exact h1 c hc h
  · exact h2 c (by omega)

end OMA.R_oeis_a035485_R1
