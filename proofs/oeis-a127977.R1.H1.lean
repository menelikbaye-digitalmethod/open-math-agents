import OMAReductions.R_oeis_a127977_R1

-- Step oeis-a127977.R1.H1: hypothesis H1 of reduction oeis-a127977.R1
-- Credit: @josusanmartin
-- The evil and odious prime counts up to 40 are compared directly by kernel evaluation.

theorem OMA.solution : OMA.R_oeis_a127977_R1.H1 := by
  show ∀ n : ℕ, n ≤ 40 → n ≠ 5 → n ≠ 6 → OMA.S_oeis_a127977.evilPrimeCount n ≤ OMA.S_oeis_a127977.odiousPrimeCount n
  decide +kernel
