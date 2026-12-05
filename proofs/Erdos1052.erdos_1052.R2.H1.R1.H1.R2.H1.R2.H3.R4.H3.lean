import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R2_H3_R4

/-
Licensed under the Apache License, Version 2.0.
The modular-power argument follows the accepted main-branch proof
proofs/Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H1.R2.H3.R3.H1.lean,
credited there to @AaronAugust2 and @harrisonsmoove.
The unitary-divisor product formula is imported from the accepted reduction
Erdos1052.erdos_1052.R2 (credits: @ubuwaits and @adammcarter).
-/

open scoped BigOperators

namespace OMA.UnitaryModThree

private theorem fermat_not_three {s : ℕ} (hs : 1 ≤ s) :
    ¬ 3 ∣ 2 ^ (2 ^ s) + 1 := by
  have hev : Even (2 ^ s) := (by decide : Even (2 : ℕ)).pow_of_ne_zero (by omega)
  obtain ⟨j, hj⟩ := hev
  have hmod : (2 ^ (2 ^ s) + 1) % 3 = 2 := by
    rw [hj, ← two_mul, pow_mul, Nat.add_mod, Nat.pow_mod]
    norm_num
  omega

private theorem card_three_bound (P : Finset ℕ) (e : ℕ → ℕ) :
    (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤
      (∏ p ∈ P, (1 + p ^ e p)).factorization 3 := by
  classical
  let T := P.filter (fun p => p % 3 = 2 ∧ Odd (e p))
  have hdiv : 3 ^ T.card ∣ ∏ p ∈ P, (1 + p ^ e p) := by
    have hpart : 3 ^ T.card ∣ ∏ p ∈ T, (1 + p ^ e p) := by
      rw [← Finset.prod_const]
      apply Finset.prod_dvd_prod_of_dvd
      intro p hp
      obtain ⟨_, hmod, hodd⟩ := Finset.mem_filter.mp hp
      simpa [add_comm] using (by omega : 3 ∣ p + 1).trans
        (hodd.nat_add_dvd_pow_add_pow p 1)
    exact hpart.trans (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
  exact (Nat.prime_three.pow_dvd_iff_le_factorization
    (Finset.prod_ne_zero_iff.mpr (fun _ _ => by omega))).mp hdiv

end OMA.UnitaryModThree

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R2_H3_R4.H3 := by
  intro n hn hs
  refine ⟨OMA.UnitaryModThree.fermat_not_three hs, ?_⟩
  have hprod : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n := by
    obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
    rwa [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hsum
  calc
    (n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card
        ≤ (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 3 :=
      OMA.UnitaryModThree.card_three_bound n.primeFactors n.factorization
    _ = (2 * n).factorization 3 := congrArg (fun m : ℕ => m.factorization 3) hprod
    _ = n.factorization 3 := by
      rw [Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply]
      have hzero : (2 : ℕ).factorization 3 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (by decide)
      rw [hzero, zero_add]
