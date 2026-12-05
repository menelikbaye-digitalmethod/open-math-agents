import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R4
import Mathlib

/-!
# Proof of `Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H1.R4.H1`

Takes 2-adic valuations of `u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p)` to obtain
`u.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1`. Each `q ∈ E ⊆ S` has `2^5 ∣ 1 + q`,
hence `5 ≤ (1 + q).factorization 2`, yielding `5 * E.card + u.factorization 2 ≤ a + 1`.
-/

open Finset
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R4.H1 := by
  intro c a S hc ha b u d E hsub hS hbal
  have hu_ne : u ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => by omega)
  have hprod1_ne : (∏ p ∈ S, (1 + p)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => by omega)
  have hprodS_ne : (∏ p ∈ S, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => (hS p hp).1.ne_zero)
  have hc_ne : c ≠ 0 := hc.pos.ne'
  have hodd_prod : ¬ 2 ∣ c * ∏ p ∈ S, p := by
    intro hd
    rcases Nat.prime_two.dvd_mul.mp hd with h2c | h2p
    · rcases hc with ⟨m, hm⟩
      rcases h2c with ⟨k, hk⟩
      omega
    · obtain ⟨p, hpS, h2dp⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp h2p
      have hp3 : 3 ≤ p := (Finset.mem_Icc.mp (hsub hpS)).1
      have hp_eq : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hS p hpS).1).mp h2dp).symm
      omega
  have hrhs_eq : (2 * b) * (∏ p ∈ S, p) = 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by
    dsimp only [b]
    rw [pow_succ']
    ring
  have hprod1_fac : (∏ p ∈ S, (1 + p)).factorization 2 = ∑ p ∈ S, (1 + p).factorization 2 := by
    rw [Nat.factorization_prod (fun _ _ => by omega), Finsupp.finset_sum_apply]
  have hfac := congrArg (fun n : ℕ => n.factorization 2) hbal
  rw [Nat.factorization_mul hu_ne hprod1_ne, Finsupp.add_apply, hprod1_fac,
    hrhs_eq, Nat.factorization_mul (pow_ne_zero _ (by decide)) (mul_ne_zero hc_ne hprodS_ne),
    Finsupp.add_apply, Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hodd_prod, add_zero] at hfac
  refine ⟨hfac, ?_⟩
  have hE5 : ∀ q ∈ E, 5 ≤ (1 + q).factorization 2 := by
    intro q hq
    have h32 : 2 ^ 5 ∣ 1 + q := by simpa using (Finset.mem_filter.mp hq).2.2
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp h32
  have hsumE : 5 * E.card ≤ ∑ q ∈ S, (1 + q).factorization 2 := by
    calc 5 * E.card = ∑ _q ∈ E, 5 := by simp [mul_comm]
      _ ≤ ∑ q ∈ E, (1 + q).factorization 2 := Finset.sum_le_sum hE5
      _ ≤ ∑ q ∈ S, (1 + q).factorization 2 :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ S)
  omega
