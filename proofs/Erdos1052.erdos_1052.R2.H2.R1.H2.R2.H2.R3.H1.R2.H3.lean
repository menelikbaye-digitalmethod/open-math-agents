import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R3_H1_R2
import Mathlib

namespace E1052H3

theorem three_dvd (a k : ℕ) (ha : a % 3 = 2) (hk : Odd k) : 3 ∣ 1 + a ^ k := by
  obtain ⟨m, rfl⟩ := hk
  have h4 : (4 : ℕ) ^ m % 3 = 1 := by
    rw [Nat.pow_mod]; norm_num
  have : a ^ (2 * m + 1) % 3 = 2 := by
    rw [Nat.pow_mod, ha, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num [Nat.pow_mod, h4]
  omega

theorem key (P : Finset ℕ) (e : ℕ → ℕ) :
    (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤
      (∏ p ∈ P, (1 + p ^ e p)).factorization 3 := by
  induction P using Finset.induction_on with
  | empty => simp
  | insert a P ha ih =>
    have hP : (∏ p ∈ P, (1 + p ^ e p)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun p _ => by positivity
    rw [Finset.filter_insert, Finset.prod_insert ha,
      Nat.factorization_mul (by positivity) hP, Finsupp.add_apply]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (fun hm => ha (Finset.mem_filter.1 hm).1)]
      have h3 : 1 ≤ (1 + a ^ e a).factorization 3 :=
        (Nat.prime_three.dvd_iff_one_le_factorization (by positivity)).1
          (three_dvd a (e a) h.1 h.2)
      omega
    · omega

end E1052H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R3_H1_R2.H3 :=
  E1052H3.key
