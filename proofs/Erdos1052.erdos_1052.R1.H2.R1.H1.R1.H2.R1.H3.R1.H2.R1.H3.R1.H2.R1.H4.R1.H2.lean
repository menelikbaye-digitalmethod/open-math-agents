import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1

-- The forced-prime lemmas are due to @adammcarter and @survexman.
-- The prime 269665073 also appears in @adammcarter's exponent-eleven sieve.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5 mod_of_dvd_two_mod_four)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1 (top_dvd)

set_option maxRecDepth 30000 in
private theorem trialDivisors : (List.range 16422).all (fun k => 269665073 % (k+2) != 0) = true := by
  decide +kernel

private theorem prime269665073 : Nat.Prime 269665073 := by
  refine Nat.prime_def_le_sqrt.mpr ⟨by decide, ?_⟩
  intro d h₂ hupper hd
  have hbound : Nat.sqrt 269665073 < 16422 := Nat.sqrt_lt.mpr (by decide)
  have hk : d-2 ∈ List.range 16422 := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp trialDivisors (d-2) hk
  simp only [bne_iff_ne, Nat.sub_add_cancel h₂] at h
  exact h (Nat.mod_eq_zero_of_dvd hd)

/-- If 131 divides the 2-adic valuation, the balance equation forces the simple
prime 269665073. Its unitary divisor sum is divisible by nine. -/
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1.H2 := by
  refine ⟨0, ?_⟩
  intro n hn hs _ _ _ _ _ _ _ _ hmod _ h131 _ _ _
  obtain ⟨hP, _, balance⟩ := setup hn hs
  obtain ⟨_, seed, _, _, _, square, _, _⟩ := facts hP (hK5 (n.factorization 5)) balance
  have cls : padicValNat 2 n % (4 * 131) = 2 * 131 :=
    mod_of_dvd_two_mod_four h131 (by decide) hmod
  have divides : 269665073 ∣ 2 ^ (2 * 131) + 1 := by decide +kernel
  have member := seed 269665073 prime269665073 (by decide) (by decide) (top_dvd cls divides)
  exact (square 3 (by decide) (by decide) (by decide) 269665073 member (by decide)).elim
