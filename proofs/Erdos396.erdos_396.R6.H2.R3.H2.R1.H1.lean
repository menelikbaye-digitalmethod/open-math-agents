import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H2_R1

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R1.H1 := by
  intro n B hn hnB
  have hfactors : (Finset.range (B + 1)).filter (fun p => p.Prime ∧ p ∣ n) =
      n.primeFactors := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_primeFactors_of_ne_zero hn.ne']
    constructor
    · exact And.right
    · intro hp
      exact ⟨Nat.lt_succ_of_le ((Nat.le_of_dvd hn hp.2).trans hnB), hp⟩
  rw [hfactors]
  apply Nat.le_log_of_pow_le (by decide : 1 < 2)
  calc
    2 ^ (∑ p ∈ n.primeFactors, Nat.log 2 p) =
        ∏ p ∈ n.primeFactors, 2 ^ Nat.log 2 p := (Finset.prod_pow_eq_pow_sum _ _ _).symm
    _ ≤ ∏ p ∈ n.primeFactors, p :=
      Finset.prod_le_prod' fun p hp => Nat.pow_log_le_self _ (Nat.prime_of_mem_primeFactors hp).ne_zero
    _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
    _ ≤ B := hnB
