import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R3

-- Credit: @quenzburn
-- Proof adapted from the merged proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R3.H2.R3.H2 (credit there: @cristian-frunze, PR #65498); same statement.
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R2.H2.R3.H2 (H2 of #62966; same statement as H2 of #62868)
-- Ported from desk-6's accepted proof of the identical step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R2.H1.R3.H2.
-- For unitary perfect n with a = v2(n): a >= 1, some odd prime factor of n divides 2^a + 1, and every
-- prime q dividing 2^a + 1 has 2^(v2(a)+1) dividing q - 1 (the order of 2^t mod q is 2^(s+1), a = 2^s t).
-- Engines: prod_eq_two_mul and two_dvd_of_isUnitaryPerfect from the merged reduction
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R1 (reached through the import chain); the order argument adapts
-- two_pow_succ_dvd_pred by ChristFollower873461 (merged
-- proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H3.R1.H1.R2.H1.lean).

namespace OMA.P_Erdos1052_OrderTwoPowAddOne

/-- An odd prime `q ∣ 2 ^ a + 1` with `a = 2 ^ s * t`, `t` odd, has `2 ^ (s + 1) ∣ q - 1`:
the order of `2 ^ t` modulo `q` is `2 ^ (s + 1)`. The case `t = 1` is `two_pow_succ_dvd_pred` of
ChristFollower873461 (merged proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H3.R1.H1.R2.H1.lean);
this is that argument with `2` replaced by `2 ^ t`. -/
theorem two_pow_succ_dvd_pred_gen {q s t : ℕ} (hq : q.Prime) (ht : t ≠ 0)
    (h : q ∣ 2 ^ (2 ^ s * t) + 1) : 2 ^ (s + 1) ∣ q - 1 := by
  have := Fact.mk hq
  have hq2 : q ≠ 2 := by
    rintro rfl
    have ht0 : 2 ^ s * t ≠ 0 := mul_ne_zero (pow_ne_zero _ two_ne_zero) ht
    exact absurd ((Nat.dvd_add_right (dvd_pow_self 2 ht0)).mp h) (by norm_num)
  have h1 : ((2 : ZMod q) ^ t) ^ 2 ^ s = -1 := by
    have h0 := (ZMod.natCast_eq_zero_iff (2 ^ (2 ^ s * t) + 1) q).mpr h
    push_cast at h0
    rw [← pow_mul, mul_comm]
    exact eq_neg_of_add_eq_zero_left h0
  have hne2 : (2 : ZMod q) ≠ 0 := by
    intro h0
    have h0' : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h0
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 q).mp h0'))
  have hne0 : (2 : ZMod q) ^ t ≠ 0 := pow_ne_zero _ hne2
  have hnot : ¬ ((2 : ZMod q) ^ t) ^ 2 ^ s = 1 := by
    rw [h1]
    intro h11
    apply hne2
    linear_combination (-1 : ZMod q) * h11
  have hfin : ((2 : ZMod q) ^ t) ^ 2 ^ (s + 1) = 1 := by
    rw [pow_succ, pow_mul, h1]
    norm_num
  have hord : orderOf ((2 : ZMod q) ^ t) = 2 ^ (s + 1) := orderOf_eq_prime_pow hnot hfin
  rw [← hord]
  exact ZMod.orderOf_dvd_card_sub_one hne0

theorem order_bound {q a : ℕ} (hq : q.Prime) (ha : a ≠ 0) (h : q ∣ 2 ^ a + 1) :
    2 ^ (padicValNat 2 a + 1) ∣ q - 1 ∧ 2 ^ (padicValNat 2 a + 1) + 1 ≤ q := by
  obtain ⟨s, t, ht, rfl⟩ := Nat.exists_eq_two_pow_mul_odd ha
  have ht0 : t ≠ 0 := by rintro rfl; exact absurd ht (by decide)
  have hv : padicValNat 2 (2 ^ s * t) = s := by
    rw [padicValNat.mul (pow_ne_zero _ two_ne_zero) ht0, padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd (fun h2 => (Nat.not_even_iff_odd.mpr ht) (even_iff_two_dvd.mpr h2)),
      add_zero]
  rw [hv]
  have hd := two_pow_succ_dvd_pred_gen hq ht0 h
  refine ⟨hd, ?_⟩
  have hq1 : 0 < q - 1 := by have := hq.two_le; omega
  have := Nat.le_of_dvd hq1 hd
  omega

end OMA.P_Erdos1052_OrderTwoPowAddOne

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R3.H2 := by
  intro n hn
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2n : 2 ∣ n := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn
  have ha : 1 ≤ padicValNat 2 n := one_le_padicValNat_of_dvd hn0 h2n
  refine ⟨ha, ?_, fun q hq hqd => OMA.P_Erdos1052_OrderTwoPowAddOne.order_bound hq (by omega) hqd⟩
  have hne1 : 2 ^ padicValNat 2 n + 1 ≠ 1 := by
    have := Nat.one_le_two_pow (n := padicValNat 2 n)
    omega
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne1
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact absurd ((Nat.dvd_add_right (dvd_pow_self 2 (by omega))).mp hqd) (by norm_num)
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn0⟩
  have hfac : 1 + 2 ^ n.factorization 2 ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem _ h2mem
  rw [Nat.factorization_def n Nat.prime_two, add_comm] at hfac
  have hq2n : q ∣ 2 * n := hqd.trans hfac
  have hqn : q ∣ n := by
    rcases (Nat.Prime.dvd_mul hq).mp hq2n with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h) hq2
    · exact h
  exact ⟨q, Finset.mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hq, hqn, hn0⟩⟩, hqd⟩

