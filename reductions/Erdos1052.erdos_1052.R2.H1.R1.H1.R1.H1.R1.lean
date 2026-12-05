import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1
import Mathlib

/-!
Zsigmondy primitive versus imprimitive multiplicative-order decomposition of repeated odd prime
divisors of `2 ^ v_2(n) + 1` in Erdos problem 1052, combined with exact 2-adic Fermat-order
congruence `2 ^ (v_2(v_2(n)) + 1) ∣ p - 1`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R1

theorem odd_prime_dvd_pow_two_add_one_pos {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : p ∣ 2 ^ a + 1) : 1 ≤ a := by
  by_contra ha
  have ha0 : a = 0 := by omega
  subst ha0
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)

theorem orderOf_two_mod_odd_prime_dvd {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : p ∣ 2 ^ a + 1) :
    orderOf (2 : ZMod p) ∣ 2 * a ∧ ¬ orderOf (2 : ZMod p) ∣ a ∧
    orderOf (2 : ZMod p) ≤ 2 * a ∧ 2 ^ (a.factorization 2 + 1) ∣ orderOf (2 : ZMod p) ∧
    2 ^ (a.factorization 2 + 1) ∣ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have ha1 : 1 ≤ a := odd_prime_dvd_pow_two_add_one_pos hp hp2 hd
  have ha0 : a ≠ 0 := by omega
  have hp_gt : 2 < p := lt_of_le_of_ne hp.two_le hp2.symm
  have hcast : ((2 ^ a + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hcast
  have hpow_a : (2 : ZMod p) ^ a = -1 := eq_neg_of_add_eq_zero_left hcast
  have hneg_ne : (-1 : ZMod p) ≠ 1 := by
    intro h
    have h2zero : ((2 : ℕ) : ZMod p) = 0 := by
      have : (2 : ZMod p) = 0 := by linear_combination -h
      simpa using this
    have h2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2zero
    exact absurd (Nat.le_of_dvd (by norm_num) h2dvd) (by omega)
  have hpow_2a : (2 : ZMod p) ^ (2 * a) = 1 := by
    rw [mul_comm, pow_mul, hpow_a]
    norm_num
  have hdvd_2a : orderOf (2 : ZMod p) ∣ 2 * a := orderOf_dvd_iff_pow_eq_one.mpr hpow_2a
  have hndvd_a : ¬ orderOf (2 : ZMod p) ∣ a := by
    intro hda
    have h1 : (2 : ZMod p) ^ a = 1 := orderOf_dvd_iff_pow_eq_one.mp hda
    exact hneg_ne (hpow_a.symm.trans h1)
  have hle_2a : orderOf (2 : ZMod p) ≤ 2 * a := Nat.le_of_dvd (by omega) hdvd_2a
  have ho0 : orderOf (2 : ZMod p) ≠ 0 := ne_zero_of_dvd_ne_zero (by omega) hdvd_2a
  have h2k_dvd : 2 ^ (a.factorization 2 + 1) ∣ orderOf (2 : ZMod p) := by
    by_contra hnot
    have hlt : (orderOf (2 : ZMod p)).factorization 2 < a.factorization 2 + 1 :=
      Nat.lt_of_not_le fun hge =>
        hnot ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two ho0).mpr hge)
    have hfac_le : ∀ q : ℕ, (orderOf (2 : ZMod p)).factorization q ≤ a.factorization q := by
      intro q
      by_cases hq2 : q = 2
      · subst hq2
        omega
      · have hle_2a_q : (orderOf (2 : ZMod p)).factorization q ≤ (2 * a).factorization q :=
          (Nat.factorization_le_iff_dvd ho0 (by omega)).mpr hdvd_2a q
        rw [Nat.factorization_mul (by norm_num) ha0, Finsupp.add_apply,
          Nat.prime_two.factorization] at hle_2a_q
        simp only [Finsupp.single_apply, Ne.symm hq2, ↓reduceIte, zero_add] at hle_2a_q
        exact hle_2a_q
    exact hndvd_a ((Nat.factorization_le_iff_dvd ho0 ha0).mp hfac_le)
  have h2ne0 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h2zero : ((2 : ℕ) : ZMod p) = 0 := by simpa using h0
    have h2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2zero
    exact absurd (Nat.le_of_dvd (by norm_num) h2dvd) (by omega)
  have hflt : orderOf (2 : ZMod p) ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one h2ne0
  exact ⟨hdvd_2a, hndvd_a, hle_2a, h2k_dvd, h2k_dvd.trans hflt⟩

theorem imprimitive_witness {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : p ∣ 2 ^ a + 1) (hlt : orderOf (2 : ZMod p) < 2 * a) :
    ∃ d ∈ Finset.range a, d ∣ a ∧ p ∣ 2 ^ d + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hdvd_2a, _, _, h2k_dvd, _⟩ := orderOf_two_mod_odd_prime_dvd hp hp2 hd
  have h2dvd_o : 2 ∣ orderOf (2 : ZMod p) :=
    (pow_dvd_pow 2 (Nat.succ_le_succ (Nat.zero_le _))).trans h2k_dvd
  refine ⟨orderOf (2 : ZMod p) / 2, Finset.mem_range.mpr (by omega), ?_, ?_⟩
  · have hm : 2 * (orderOf (2 : ZMod p) / 2) = orderOf (2 : ZMod p) := Nat.mul_div_cancel' h2dvd_o
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) (hm.symm ▸ hdvd_2a)
  · set d := orderOf (2 : ZMod p) / 2
    have hm : 2 * d = orderOf (2 : ZMod p) := Nat.mul_div_cancel' h2dvd_o
    have hd0 : 0 < d := by
      have ho0 : orderOf (2 : ZMod p) ≠ 0 :=
        ne_zero_of_dvd_ne_zero (by have := odd_prime_dvd_pow_two_add_one_pos hp hp2 hd; omega) hdvd_2a
      omega
    have hsq : ((2 : ZMod p) ^ d) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, hm, pow_orderOf_eq_one]
    have hne1 : (2 : ZMod p) ^ d ≠ 1 := by
      intro h1
      have hdvd_d : orderOf (2 : ZMod p) ∣ d := orderOf_dvd_iff_pow_eq_one.mpr h1
      rw [← hm] at hdvd_d
      have hle : 2 * d ≤ d := Nat.le_of_dvd hd0 hdvd_d
      omega
    have heq : (2 : ZMod p) ^ d = -1 := (sq_eq_one_iff.mp hsq).resolve_left hne1
    have hcast : ((2 ^ d + 1 : ℕ) : ZMod p) = 0 := by
      push_cast
      rw [heq]
      ring
    exact (ZMod.natCast_eq_zero_iff _ _).mp hcast

/-- Primitive repeated odd prime divisors of `2 ^ v_2(n) + 1`, where `orderOf (2 : ZMod p) = 2 * a`. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let a := n.factorization 2
    4 ≤ S.card →
    (R.filter (fun p => p ∣ 2 ^ a + 1 ∧ orderOf (2 : ZMod p) = 2 * a ∧ 2 * a ∣ p - 1)).card ≤ K

/-- Imprimitive repeated odd prime divisors of `2 ^ v_2(n) + 1`, splitting off a strict divisor `d ∣ a`. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let a := n.factorization 2
    4 ≤ S.card →
    (R.filter (fun p => p ∣ 2 ^ a + 1 ∧ orderOf (2 : ZMod p) < 2 * a ∧
      2 ^ (a.factorization 2 + 1) ∣ p - 1 ∧ ∃ d ∈ Finset.range a, d ∣ a ∧ p ∣ 2 ^ d + 1)).card ≤ K

/-- Reduction combining the primitive and imprimitive order bounds into the parent support bound. -/
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1.H1 := by
  rintro ⟨K1, hK1⟩ ⟨K2, hK2⟩
  refine ⟨K1 + K2, fun n hn => ?_⟩
  dsimp only
  intro hS4
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  set a := n.factorization 2
  set D := R.filter (fun p => p ∣ 2 ^ a + 1)
  set D1 := R.filter (fun p => p ∣ 2 ^ a + 1 ∧ orderOf (2 : ZMod p) = 2 * a ∧ 2 * a ∣ p - 1)
  set D2 := R.filter (fun p => p ∣ 2 ^ a + 1 ∧ orderOf (2 : ZMod p) < 2 * a ∧
    2 ^ (a.factorization 2 + 1) ∣ p - 1 ∧ ∃ d ∈ Finset.range a, d ∣ a ∧ p ∣ 2 ^ d + 1)
  have hsub : D ⊆ D1 ∪ D2 := by
    intro p hp
    obtain ⟨hpR, hpd⟩ := Finset.mem_filter.mp hp
    have hpf : p ∈ n.primeFactors := (Finset.mem_filter.mp hpR).1
    have hp2 : p ≠ 2 := (Finset.mem_filter.mp hpR).2.1
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpf
    obtain ⟨_, _, hle_2a, _, h2k_p⟩ := orderOf_two_mod_odd_prime_dvd hpp hp2 hpd
    by_cases hprim : orderOf (2 : ZMod p) = 2 * a
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpR, hpd, hprim, ?_⟩)
      have : Fact p.Prime := ⟨hpp⟩
      have h2ne0 : (2 : ZMod p) ≠ 0 := by
        intro h0
        have h2zero : ((2 : ℕ) : ZMod p) = 0 := by simpa using h0
        have h2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2zero
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp h2dvd)
      exact hprim ▸ ZMod.orderOf_dvd_card_sub_one h2ne0
    · have hlt : orderOf (2 : ZMod p) < 2 * a := lt_of_le_of_ne hle_2a hprim
      exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hpR, hpd, hlt, h2k_p, imprimitive_witness hpp hp2 hpd hlt⟩)
  calc D.card
      ≤ (D1 ∪ D2).card := Finset.card_le_card hsub
    _ ≤ D1.card + D2.card := Finset.card_union_le D1 D2
    _ ≤ K1 + K2 := add_le_add (hK1 n hn hS4) (hK2 n hn hS4)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R1
