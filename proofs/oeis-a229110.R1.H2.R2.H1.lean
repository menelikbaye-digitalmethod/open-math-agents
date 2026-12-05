import OMAReductions.R_oeis_a229110_R1_H2_R2

-- Step oeis-a229110.R1.H2.R2.H1: hypothesis H1 of reduction oeis-a229110.R1.H2.R2
-- Credit: @MatEE404
-- H1 := ∀ n : ℕ, Odd n → n.primeFactors.card ≤ 5 →   OMA.S_oeis_a229110.sigmaFun n < 3 * n

theorem OMA.solution : OMA.R_oeis_a229110_R1_H2_R2.H1 := by
  exact OMA.R_oeis_a229110_R1_H2_R2.verified_small
