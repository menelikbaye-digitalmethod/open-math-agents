import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R4
import Mathlib

/-!
# Proof of `Erdos1052.erdos_1052.R2.H2.R3.H2.R3.H2.R4.H1`

Takes 2-adic valuations of `u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p)` to obtain
`u.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1`. Along any high-jump chain
`f 0, …, f L ∈ S`, each step satisfies `32 * f (i + 1) ≤ 1 + f i`, forcing `f (i + 1) < f i`.
Thus `(Finset.range L).image f ⊆ S` has cardinality `L` with every element contributing at least `5`
to the 2-adic sum, yielding `5 * L + u.factorization 2 ≤ a + 1`.
-/

open Finset
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R4.H1 := by
  intro c a L S f hc ha b u hsub hS hbal hfS hchain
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
  have hstep_lt : ∀ i < L, f (i + 1) < f i := by
    intro i hi
    obtain ⟨h32, hord⟩ := hchain i hi
    have hv5 : 5 ≤ (1 + f i).factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using h32)
    have hpow32 : 32 ≤ 2 ^ (1 + f i).factorization 2 := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hv5
    have hmul : 2 ^ (1 + f i).factorization 2 * f (i + 1) = 1 + f i := by
      rw [← hord]
      exact Nat.ordProj_mul_ordCompl_eq_self (1 + f i) 2
    have hfi1_ge3 : 3 ≤ f (i + 1) := (Finset.mem_Icc.mp (hsub (hfS (i + 1) (by omega)))).1
    have h32mul : 32 * f (i + 1) ≤ 1 + f i := by
      calc 32 * f (i + 1) ≤ 2 ^ (1 + f i).factorization 2 * f (i + 1) :=
            Nat.mul_le_mul_right _ hpow32
        _ = 1 + f i := hmul
    omega
  have hanti : ∀ i j, i < j → j ≤ L → f j < f i := by
    intro i j hij hjL
    induction j with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hij) with rfl | hlt
      · exact hstep_lt i (by omega)
      · exact (hstep_lt k (by omega)).trans (ih hlt (by omega))
  have hinj : Set.InjOn f (Finset.range L : Set ℕ) := by
    intro i hi j hj heq
    have hiL : i < L := Finset.mem_range.mp hi
    have hjL : j < L := Finset.mem_range.mp hj
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd heq (ne_of_gt (hanti i j hlt (by omega)))
    · rfl
    · exact absurd heq (ne_of_lt (hanti j i hgt (by omega)))
  let C : Finset ℕ := (Finset.range L).image f
  have hCcard : C.card = L := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hCsub : C ⊆ S := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
    exact hfS i (by have := Finset.mem_range.mp hi; omega)
  have hC5 : ∀ q ∈ C, 5 ≤ (1 + q).factorization 2 := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
    have h32 : 2 ^ 5 ∣ 1 + f i := by simpa using (hchain i (Finset.mem_range.mp hi)).1
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp h32
  have hsumC : 5 * L ≤ ∑ q ∈ S, (1 + q).factorization 2 := by
    calc 5 * L = 5 * C.card := by rw [hCcard]
      _ = ∑ _q ∈ C, 5 := by simp [mul_comm]
      _ ≤ ∑ q ∈ C, (1 + q).factorization 2 := Finset.sum_le_sum hC5
      _ ≤ ∑ q ∈ S, (1 + q).factorization 2 := Finset.sum_le_sum_of_subset hCsub
  omega
