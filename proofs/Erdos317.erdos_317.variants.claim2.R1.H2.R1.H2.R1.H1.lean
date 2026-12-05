import OMAReductions.R_Erdos317_erdos_317_variants_claim2_R1_H2_R1_H2_R1
import Mathlib

namespace A7E317

open Finset Nat

theorem small_part (n : ℕ) (n_pos : 0 < n) :
    ∏ p ∈ Finset.range (2 * n / 3 + 1), p ^ (centralBinom n).factorization p ≤
      (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) := by
  have n2_pos : 1 ≤ 2 * n := mul_pos (zero_lt_two' ℕ) n_pos
  let S := {p ∈ Finset.range (2 * n / 3 + 1) | Nat.Prime p}
  let f x := x ^ n.centralBinom.factorization x
  have : ∏ x ∈ S, f x = ∏ x ∈ Finset.range (2 * n / 3 + 1), f x := by
    refine Finset.prod_filter_of_ne fun p _ h => ?_
    contrapose h; dsimp only [f]
    rw [Nat.factorization_eq_zero_of_not_prime n.centralBinom h, _root_.pow_zero]
  rw [← this, ← Finset.prod_filter_mul_prod_filter_not S (· ≤ Nat.sqrt (2 * n))]
  apply mul_le_mul'
  · refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2 * n)).trans ?_
    · exact Nat.pow_factorization_choose_le (mul_pos two_pos n_pos)
    have : (Finset.Icc 1 (Nat.sqrt (2 * n))).card = Nat.sqrt (2 * n) := by
      rw [Nat.card_Icc, Nat.add_sub_cancel]
    rw [Finset.prod_const]
    refine pow_right_mono₀ n2_pos ((Finset.card_le_card fun x hx => ?_).trans this.le)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.1 h1).2.one_lt.le, h2⟩
  · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
    refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
      refine (pow_right_mono₀ (Finset.mem_filter.1 h1).2.one_lt.le ?_).trans (pow_one p).le
      exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp <| not_le.1 h2)
    refine Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) ?_
    exact fun p hp _ => (Finset.mem_filter.1 hp).2.one_lt.le

theorem cb_bound (m : ℕ) (hm : 2 < m) :
    m.centralBinom ≤ (2 * m) ^ Nat.sqrt (2 * m) * 4 ^ (2 * m / 3) *
      (2 * m) ^ ((Finset.Ico (m + 1) (2 * m + 1)).filter Nat.Prime).card := by
  have hm0 : 0 < m := by omega
  rw [← Nat.prod_pow_factorization_centralBinom m]
  rw [← Finset.prod_range_mul_prod_Ico _ (show m + 1 ≤ 2 * m + 1 by omega)]
  rw [← Finset.prod_range_mul_prod_Ico _ (show 2 * m / 3 + 1 ≤ m + 1 by omega)]
  have hmid : ∏ p ∈ Finset.Ico (2 * m / 3 + 1) (m + 1), p ^ (centralBinom m).factorization p = 1 := by
    apply Finset.prod_eq_one
    intro p hp
    rw [Finset.mem_Ico] at hp
    rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hm (by omega) (by omega),
      pow_zero]
  rw [hmid, mul_one]
  apply Nat.mul_le_mul (small_part m hm0)
  calc ∏ p ∈ Finset.Ico (m + 1) (2 * m + 1), p ^ (centralBinom m).factorization p
      = ∏ p ∈ (Finset.Ico (m + 1) (2 * m + 1)).filter Nat.Prime,
          p ^ (centralBinom m).factorization p := by
        refine (Finset.prod_filter_of_ne (fun p _ h => ?_)).symm
        by_contra hp
        exact h (by rw [Nat.factorization_eq_zero_of_not_prime _ hp, pow_zero])
    _ ≤ ∏ p ∈ (Finset.Ico (m + 1) (2 * m + 1)).filter Nat.Prime, (2 * m) :=
        Finset.prod_le_prod' (fun p _ => Nat.pow_factorization_choose_le (by omega))
    _ = _ := Finset.prod_const _

theorem pow_big (k : ℕ) (hk : 12 ≤ k) : 96 * (k + 1) ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ]; omega

end A7E317

theorem OMA.solution : OMA.R_Erdos317_erdos_317_variants_claim2_R1_H2_R1_H2_R1.H1 := by
  rw [OMA.R_Erdos317_erdos_317_variants_claim2_R1_H2_R1_H2_R1.H1, Filter.eventually_atTop]
  refine ⟨2 ^ 24, fun n hn => ?_⟩
  have hℓ : 24 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) hn
  have h224 : (2:ℕ) ^ 24 = 16777216 := by norm_num
  rw [h224] at hn
  have hn2 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hn1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  set ℓ := Nat.log 2 n with hℓdef
  set m := n / 2 with hmdef
  have hnm : n ≤ 2 * m + 1 := by omega
  have hmn : 2 * m ≤ n := by omega
  set K := ((Finset.Ico (m + 1) (2 * m + 1)).filter Nat.Prime).card with hK
  have hsub : K ≤ ((Nat.primesLE n).filter fun q => n < 2 * q).card := by
    apply Finset.card_le_card
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Ico] at hp
    rw [Finset.mem_filter, Nat.mem_primesLE]
    exact ⟨⟨by omega, hp.2⟩, by omega⟩
  refine lt_of_lt_of_le ?_ hsub
  by_contra hcon
  push_neg at hcon
  have h4K : 4 * ℓ * K ≤ n := le_trans (Nat.mul_le_mul_left _ hcon) (Nat.mul_div_le n (4 * ℓ))
  have hm2 : 2 < m := by omega
  have hcb := A7E317.cb_bound m hm2
  have h4 := Nat.four_pow_lt_mul_centralBinom m (by omega)
  have h2m : 2 * m ≤ 2 ^ (ℓ + 1) := le_trans hmn hn2.le
  have hmm : m ≤ 2 ^ (ℓ + 1) := le_trans (by omega) h2m
  have hexp : 2 * m < (ℓ + 1) + (ℓ + 1) * Nat.sqrt (2 * m) + 2 * (2 * m / 3) + (ℓ + 1) * K := by
    have key : 2 ^ (2 * m) <
        2 ^ ((ℓ + 1) + (ℓ + 1) * Nat.sqrt (2 * m) + 2 * (2 * m / 3) + (ℓ + 1) * K) := by
      calc 2 ^ (2 * m) = 4 ^ m := by rw [pow_mul]; norm_num
        _ < m * m.centralBinom := h4
        _ ≤ m * ((2 * m) ^ Nat.sqrt (2 * m) * 4 ^ (2 * m / 3) * (2 * m) ^ K) :=
          Nat.mul_le_mul_left _ hcb
        _ ≤ 2 ^ (ℓ + 1) * ((2 ^ (ℓ + 1)) ^ Nat.sqrt (2 * m) * 4 ^ (2 * m / 3) *
              (2 ^ (ℓ + 1)) ^ K) := by
          gcongr
        _ = 2 ^ ((ℓ + 1) + (ℓ + 1) * Nat.sqrt (2 * m) + 2 * (2 * m / 3) + (ℓ + 1) * K) := by
          rw [show (4:ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_mul]
          ring
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 key
  have hD : 3 * (2 * m / 3) ≤ 2 * m := Nat.mul_div_le (2 * m) 3
  have hs : Nat.sqrt (2 * m) ≤ Nat.sqrt n := Nat.sqrt_le_sqrt hmn
  have hS2 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  have hk : 48 * (ℓ + 1) ≤ Nat.sqrt n := by
    have h12 : 12 ≤ ℓ / 2 := by omega
    have hpb := A7E317.pow_big (ℓ / 2) h12
    have hsq : 2 ^ (ℓ / 2) ≤ Nat.sqrt n := by
      rw [Nat.le_sqrt']
      calc (2 ^ (ℓ / 2)) ^ 2 = 2 ^ (2 * (ℓ / 2)) := by rw [← pow_mul, mul_comm]
        _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ n := hn1
    calc 48 * (ℓ + 1) ≤ 96 * (ℓ / 2 + 1) := by omega
      _ ≤ 2 ^ (ℓ / 2) := hpb
      _ ≤ Nat.sqrt n := hsq
  set s := Nat.sqrt (2 * m) with hsdef
  set S := Nat.sqrt n with hSdef
  set D := 2 * m / 3 with hDdef
  have P1 := Nat.mul_le_mul_left (12 * ℓ) hexp
  have P2 := Nat.mul_le_mul_left ℓ hD
  have P3 := Nat.mul_le_mul_left (ℓ + 1) h4K
  have P4 := Nat.mul_le_mul_left (ℓ + 1) hnm
  have P5 := Nat.mul_le_mul_right m hℓ
  have hmQ : m ≤ 12 * (ℓ + 1) * (s + 1) + 1 := by
    by_contra h
    push_neg at h
    have P6 := Nat.mul_le_mul_left ℓ h
    nlinarith
  have Q1 := Nat.mul_le_mul_right (s + 1) hk
  have Q2 := Nat.mul_le_mul_left S (show s + 1 ≤ S + 1 by omega)
  have h48 : 48 ≤ S := by omega
  have Q3 := Nat.mul_le_mul_right S h48
  nlinarith
