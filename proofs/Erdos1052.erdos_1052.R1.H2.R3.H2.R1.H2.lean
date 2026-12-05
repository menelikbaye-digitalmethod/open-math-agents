import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1.H2 := by
  intro a P e ha hP hbal
  have h2a_ndvd : ¬ 2 ∣ 1 + 2 ^ a := by
    obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
    rw [pow_succ]
    omega
  have h2a_fac : (1 + 2 ^ a).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd h2a_ndvd
  have hprod1_ne : ∏ p ∈ P, (1 + p ^ e p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => by omega
  have hprod2_ne : ∏ p ∈ P, p ^ e p ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hP p hp).1.ne_zero
  have hprod1_fac : (∏ p ∈ P, (1 + p ^ e p)).factorization 2 =
      ∑ p ∈ P, (1 + p ^ e p).factorization 2 := by
    rw [Nat.factorization_prod (fun _ _ => by omega), Finsupp.finsetSum_apply]
  have hprod2_fac : (∏ p ∈ P, p ^ e p).factorization 2 = 0 := by
    rw [Nat.factorization_prod (fun p hp => pow_ne_zero _ (hP p hp).1.ne_zero),
      Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [(hP p hp).1.factorization_pow, Finsupp.single_apply, if_neg (hP p hp).2]
  have hf := congrArg (fun x => x.factorization 2) hbal
  rw [Nat.factorization_mul (by positivity) hprod1_ne, Finsupp.add_apply,
    h2a_fac, hprod1_fac,
    Nat.factorization_mul (by positivity) hprod2_ne, Finsupp.add_apply,
    Nat.prime_two.factorization_pow, Finsupp.single_eq_same, hprod2_fac] at hf
  omega
