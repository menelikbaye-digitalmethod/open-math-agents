import OMAReductions.R_oeis_a338790_R1_H1_R1

-- Step oeis-a338790.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a338790.R1.H1.R1
-- Credit: @sonyafarmer54-art
-- H2 := ∀ n : ℕ, 1 < n → rad n ^ 2 = ArithmeticFunction.sigma 1 n →     2 ∣ n ∧ (∃ p ∈ n.primeFactors, n.factorization p = 1) ∧       (∃ q ∈ n.primeFactors, 2 ≤ n.factorization q)

theorem OMA.solution : OMA.R_oeis_a338790_R1_H1_R1.H2 := by
  intro n h1 h
  exact OMA.R_oeis_a338790_R1.structure_thm n h1 h

