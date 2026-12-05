import OMAReductions.R_oeis_a088249_R2

-- Step oeis-a088249.R2.H1: hypothesis H1 of reduction oeis-a088249.R2
-- Credit: @sonyafarmer54-art
-- H1 := ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → msd10 q ∈ ({2,4,5,6,8} : Finset ℕ) → ¬ ∃ p, IsPalindromicPrimeStartingWith q p

-- The merged reduction file already carries a complete proof of this hypothesis: its theorem easy_part
-- shows that a palindrome beginning with such a prime ends in 2, 4, 5, 6 or 8, so the only prime
-- candidates are 2 and 5, which are too short. This file only records that theorem as the solution.
theorem OMA.solution : OMA.R_oeis_a088249_R2.H1 :=
  OMA.R_oeis_a088249_R2.easy_part
