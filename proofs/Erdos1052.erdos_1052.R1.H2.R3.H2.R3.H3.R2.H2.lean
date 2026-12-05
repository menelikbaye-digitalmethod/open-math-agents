import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R3_H3_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R3.H2.R3.H3.R2.H2: hypothesis H2 of
-- reduction Erdos1052.erdos_1052.R1.H2.R3.H2.R3.H3.R2.
-- Proof: for p % 3 = 2 and e odd, p ^ e % 3 = 2, so 3 divides 1 + p ^ e.
-- Hence 3 ^ card divides the product over the filter, which divides the
-- product over P (all factors are positive), and the bound follows from
-- Nat.Prime.pow_dvd_iff_le_factorization.

namespace Desk4R21

theorem three_dvd_one_add_pow (p e : ℕ) (hp : p % 3 = 2) (he : Odd e) :
    3 ∣ 1 + p ^ e := by
  obtain ⟨k, rfl⟩ := he
  have h : p ^ (2 * k + 1) % 3 = 2 := by
    rw [Nat.pow_mod, hp, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  omega

end Desk4R21

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R3_H3_R2.H2 := by
  intro P e
  have hne : (∏ p ∈ P, (1 + p ^ e p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p _ => by omega)
  rw [← Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hne]
  calc 3 ^ (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card
        = ∏ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), 3 := (Finset.prod_const 3).symm
    _ ∣ ∏ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), (1 + p ^ e p) :=
        Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => by
          rw [Finset.mem_filter] at hp
          exact Desk4R21.three_dvd_one_add_pow p (e p) hp.2.1 hp.2.2)
    _ ∣ ∏ p ∈ P, (1 + p ^ e p) :=
        Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
