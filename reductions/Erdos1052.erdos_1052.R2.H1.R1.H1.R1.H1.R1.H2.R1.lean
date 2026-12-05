import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
# Reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H1.R1.H2.R1

Refines the imprimitive repeated-prime divisor branch `H2` of
`Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H1.R1` using the half-order `d0 = orderOf (2 : ZMod p) / 2`:
1. Unconditionally proves `d0 | a`, `3 * d0 <= a`, `3 * 2 ^ (a.factorization 2) <= a`, and
   `p | 2 ^ d0 + 1` for every odd prime `p | 2 ^ a + 1` with `orderOf (2 : ZMod p) < 2 * a`.
   In particular, pure power-of-two exponents `a < 3 * 2 ^ (a.factorization 2)` admit zero
   imprimitive divisors.
2. Splits the remaining imprimitive divisors into:
   - `H1`: exact Fermat-level divisors `p | 2 ^ (2 ^ (a.factorization 2)) + 1` with
     `orderOf (2 : ZMod p) = 2 ^ (a.factorization 2 + 1)`.
   - `H2`: strict intermediate-order divisors with `2 ^ (a.factorization 2 + 1) < orderOf (2 : ZMod p) < 2 * a`,
     `d0 | a`, `3 * d0 <= a`, and `p | 2 ^ d0 + 1`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R1 hiding H1 H2 main

theorem half_order_facts {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : p ∣ 2 ^ a + 1) (hlt : orderOf (2 : ZMod p) < 2 * a) :
    2 ^ (a.factorization 2 + 1) ≤ orderOf (2 : ZMod p) ∧
    (orderOf (2 : ZMod p) / 2) ∣ a ∧
    3 * (orderOf (2 : ZMod p) / 2) ≤ a ∧
    3 * 2 ^ a.factorization 2 ≤ a ∧
    p ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1 ∧
    ((orderOf (2 : ZMod p) = 2 ^ (a.factorization 2 + 1) ∧
        p ∣ 2 ^ (2 ^ a.factorization 2) + 1 ∧
        2 ^ (a.factorization 2 + 1) ∣ p - 1) ∨
      2 ^ (a.factorization 2 + 1) < orderOf (2 : ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hdvd_2a, hndvd_a, _, h2k_dvd, h2k_p⟩ := orderOf_two_mod_odd_prime_dvd hp hp2 hd
  have ha1 : 1 ≤ a := odd_prime_dvd_pow_two_add_one_pos hp hp2 hd
  have ho0 : orderOf (2 : ZMod p) ≠ 0 := ne_zero_of_dvd_ne_zero (by omega) hdvd_2a
  have h2_le_o : 2 ^ (a.factorization 2 + 1) ≤ orderOf (2 : ZMod p) :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero ho0) h2k_dvd
  have h2dvd_o : 2 ∣ orderOf (2 : ZMod p) :=
    (pow_dvd_pow 2 (Nat.succ_le_succ (Nat.zero_le _))).trans h2k_dvd
  set d0 := orderOf (2 : ZMod p) / 2
  have hm : 2 * d0 = orderOf (2 : ZMod p) := Nat.mul_div_cancel' h2dvd_o
  have hd0_dvd : d0 ∣ a := Nat.dvd_of_mul_dvd_mul_left (by norm_num) (hm.symm ▸ hdvd_2a)
  have hd0_pos : 0 < d0 := by omega
  have hq_not_even : ¬ 2 ∣ a / d0 := by
    rintro ⟨k, hk⟩
    have ha_eq : a = orderOf (2 : ZMod p) * k := by
      calc a = d0 * (a / d0) := (Nat.mul_div_cancel' hd0_dvd).symm
        _ = d0 * (2 * k) := by rw [hk]
        _ = (2 * d0) * k := by ring
        _ = orderOf (2 : ZMod p) * k := by rw [hm]
    exact hndvd_a ⟨k, ha_eq⟩
  have hq_ne1 : a / d0 ≠ 1 := by
    intro hq1
    have ha_eq : a = d0 := by
      calc a = d0 * (a / d0) := (Nat.mul_div_cancel' hd0_dvd).symm
        _ = d0 * 1 := by rw [hq1]
        _ = d0 := mul_one d0
    omega
  have hq_pos : 1 ≤ a / d0 := Nat.div_pos (Nat.le_of_dvd (by omega) hd0_dvd) hd0_pos
  have hq_ge3 : 3 ≤ a / d0 := by omega
  have h3d0_le : 3 * d0 ≤ a := by
    calc 3 * d0 = d0 * 3 := mul_comm 3 d0
      _ ≤ d0 * (a / d0) := Nat.mul_le_mul_left d0 hq_ge3
      _ = a := Nat.mul_div_cancel' hd0_dvd
  have h2v_le_d0 : 2 ^ a.factorization 2 ≤ d0 := by
    have hpow : 2 ^ (a.factorization 2 + 1) = 2 * 2 ^ a.factorization 2 := by
      rw [pow_succ']
    omega
  have h3_2v_le : 3 * 2 ^ a.factorization 2 ≤ a := le_trans (Nat.mul_le_mul_left 3 h2v_le_d0) h3d0_le
  have hsq : ((2 : ZMod p) ^ d0) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, hm, pow_orderOf_eq_one]
  have hne1 : (2 : ZMod p) ^ d0 ≠ 1 := by
    intro h1
    have hdvd_d : orderOf (2 : ZMod p) ∣ d0 := orderOf_dvd_iff_pow_eq_one.mpr h1
    rw [← hm] at hdvd_d
    have hle : 2 * d0 ≤ d0 := Nat.le_of_dvd hd0_pos hdvd_d
    omega
  have heq : (2 : ZMod p) ^ d0 = -1 := (sq_eq_one_iff.mp hsq).resolve_left hne1
  have hcast : ((2 ^ d0 + 1 : ℕ) : ZMod p) = 0 := by
    push_cast
    rw [heq]
    ring
  have hd_d0 : p ∣ 2 ^ d0 + 1 := (ZMod.natCast_eq_zero_iff _ _).mp hcast
  refine ⟨h2_le_o, hd0_dvd, h3d0_le, h3_2v_le, hd_d0, ?_⟩
  rcases eq_or_lt_of_le h2_le_o with h_eq | h_lt
  · left
    have hpow : 2 ^ (a.factorization 2 + 1) = 2 * 2 ^ a.factorization 2 := by
      rw [pow_succ']
    have hd0_eq : d0 = 2 ^ a.factorization 2 := by omega
    refine ⟨h_eq.symm, ?_, h2k_p⟩
    rwa [← hd0_eq]
  · exact Or.inr h_lt

/-- Exact Fermat-level imprimitive divisors `p | 2 ^ (2 ^ v_2(a)) + 1`. -/
def H1 : Prop :=
  ∃ K1 : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let a := n.factorization 2
    4 ≤ S.card → 3 * 2 ^ a.factorization 2 ≤ a →
    (R.filter (fun p => p ∣ 2 ^ (2 ^ a.factorization 2) + 1 ∧
      orderOf (2 : ZMod p) = 2 ^ (a.factorization 2 + 1) ∧
      2 ^ (a.factorization 2 + 1) ∣ p - 1)).card ≤ K1

/-- Strict intermediate-order imprimitive divisors with `2 ^ (v_2(a) + 1) < orderOf (2 : ZMod p) < 2 * a`. -/
def H2 : Prop :=
  ∃ K2 : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let a := n.factorization 2
    4 ≤ S.card → 3 * 2 ^ a.factorization 2 ≤ a →
    (R.filter (fun p => p ∣ 2 ^ a + 1 ∧
      2 ^ (a.factorization 2 + 1) < orderOf (2 : ZMod p) ∧
      orderOf (2 : ZMod p) < 2 * a ∧
      (orderOf (2 : ZMod p) / 2) ∣ a ∧
      3 * (orderOf (2 : ZMod p) / 2) ≤ a ∧
      p ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1)).card ≤ K2

theorem main :
    H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R1.H2 := by
  rintro ⟨K1, hK1⟩ ⟨K2, hK2⟩
  refine ⟨K1 + K2, fun n hn => ?_⟩
  dsimp only
  intro hS4
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  set a := n.factorization 2
  set D := R.filter (fun p => p ∣ 2 ^ a + 1 ∧ orderOf (2 : ZMod p) < 2 * a ∧
    2 ^ (a.factorization 2 + 1) ∣ p - 1 ∧ ∃ d ∈ Finset.range a, d ∣ a ∧ p ∣ 2 ^ d + 1)
  by_cases h3_2v : 3 * 2 ^ a.factorization 2 ≤ a
  · set D1 := R.filter (fun p => p ∣ 2 ^ (2 ^ a.factorization 2) + 1 ∧
      orderOf (2 : ZMod p) = 2 ^ (a.factorization 2 + 1) ∧
      2 ^ (a.factorization 2 + 1) ∣ p - 1)
    set D2 := R.filter (fun p => p ∣ 2 ^ a + 1 ∧
      2 ^ (a.factorization 2 + 1) < orderOf (2 : ZMod p) ∧
      orderOf (2 : ZMod p) < 2 * a ∧
      (orderOf (2 : ZMod p) / 2) ∣ a ∧
      3 * (orderOf (2 : ZMod p) / 2) ≤ a ∧
      p ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1)
    have hsub : D ⊆ D1 ∪ D2 := by
      intro p hp
      obtain ⟨hpR, hd, hlt, _, _⟩ := Finset.mem_filter.mp hp
      have hpf : p ∈ n.primeFactors := (Finset.mem_filter.mp hpR).1
      have hp2 : p ≠ 2 := (Finset.mem_filter.mp hpR).2.1
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpf
      obtain ⟨_, hd0_dvd, h3d0, _, hd_d0, hsplit⟩ := half_order_facts hpp hp2 hd hlt
      rcases hsplit with ⟨hord_eq, hd_fv, hd_p⟩ | hord_lt
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpR, hd_fv, hord_eq, hd_p⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hpR, hd, hord_lt, hlt, hd0_dvd, h3d0, hd_d0⟩)
    calc D.card
        ≤ (D1 ∪ D2).card := Finset.card_le_card hsub
      _ ≤ D1.card + D2.card := Finset.card_union_le D1 D2
      _ ≤ K1 + K2 := add_le_add (hK1 n hn hS4 h3_2v) (hK2 n hn hS4 h3_2v)
  · have hemp : D = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p hpR ⟨hd, hlt, _⟩
      have hpf : p ∈ n.primeFactors := (Finset.mem_filter.mp hpR).1
      have hp2 : p ≠ 2 := (Finset.mem_filter.mp hpR).2.1
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpf
      obtain ⟨_, _, _, h3_2v_le, _, _⟩ := half_order_facts hpp hp2 hd hlt
      exact h3_2v h3_2v_le
    rw [hemp]
    simp

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R1_H2_R1
