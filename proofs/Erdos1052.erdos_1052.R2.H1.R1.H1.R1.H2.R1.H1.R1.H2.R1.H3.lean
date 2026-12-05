import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- The unitary-divisor product formula in R2 is credited there to @adammcarter.
private theorem dvd_of_seed {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hpos : n.factorization 2 ≠ 0) (hq : q.Prime) (hq2 : ¬ q ∣ 2)
    (hseed : q ∣ 2 ^ n.factorization 2 + 1) : q ∣ n := by
  have htwo : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    exact hpos
  have hfactor := Finset.dvd_prod_of_mem (fun p : ℕ => 1 + p ^ n.factorization p) htwo
  have hdiv := (show q ∣ 1 + 2 ^ n.factorization 2 by
    simpa [Nat.add_comm] using hseed).trans hfactor
  rw [← OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn.2.ne',
    (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn).2] at hdiv
  exact (hq.dvd_mul.mp hdiv).resolve_left hq2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
  refine ⟨0, ?_⟩
  rintro n hn ⟨ha, hno⟩
  exfalso
  apply hno
  let k := n.factorization 2 / 4
  have hk : n.factorization 2 = 4 * k + 2 := by dsimp [k]; omega
  have hseed : 5 ∣ 2 ^ n.factorization 2 + 1 := by
    apply Nat.modEq_zero_iff_dvd.mp
    rw [hk, pow_add, pow_mul]
    have hbase : 2 ^ 4 ≡ 1 [MOD 5] := by decide
    have hmod := ((hbase.pow k).mul (Nat.ModEq.refl (2 ^ 2))).add (Nat.ModEq.refl 1)
    norm_num [Nat.ModEq] at hmod ⊢
    exact hmod
  exact dvd_of_seed hn (by omega) (by decide) (by decide) hseed
