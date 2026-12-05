import OMAReductions.R_oeis_a088249_R2

-- Step oeis-a088249.R2.H2: hypothesis H2 of reduction oeis-a088249.R2
-- Credit: @sonyafarmer54-art
-- H2 := ∀ q : ℕ, q ≤ 300 → q.Prime → msd10 q ∉ ({2,4,5,6,8} : Finset ℕ) → ∃ p, IsPalindromicPrimeStartingWith q p

-- The merged reduction file already carries a complete proof of this hypothesis: its theorem
-- finite_part exhibits, for every prime q ≤ 300 whose leading digit is not 2, 4, 5, 6 or 8, an explicit
-- palindromic prime beginning with q. This file only records that theorem as the solution of the step.
theorem OMA.solution : OMA.R_oeis_a088249_R2.H2 :=
  OMA.R_oeis_a088249_R2.finite_part
