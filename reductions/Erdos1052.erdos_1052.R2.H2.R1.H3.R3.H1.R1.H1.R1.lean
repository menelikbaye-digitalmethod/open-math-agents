import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1
import Mathlib

/-!
# Reduction Erdos1052.erdos_1052.R2.H2.R1.H3.R3.H1.R1.H1.R1

Decomposes simple Fermat-root primes `p in S` dividing `2 ^ a + 1` in the multi-prime core
branch `Erdos1052.erdos_1052.R2.H2.R1.H3.R3.H1.R1` by multiplicative order `orderOf (2 : ZMod p)`:
1. Unconditionally proves `orderOf (2 : ZMod p) <= 2 * a` and splits into:
   - Primitive case (`H1`): `orderOf (2 : ZMod p) = 2 * a`, giving `2 * a | p - 1` and
     `2 * a + 1 <= p`.
   - Imprimitive case (`H2`): `orderOf (2 : ZMod p) < 2 * a`, extracting the half-order
     `d0 = orderOf (2 : ZMod p) / 2` with `d0 | a`, `3 * d0 <= a`, `p | 2 ^ d0 + 1`, and
     `3 * 2 ^ (a.factorization 2) <= a`.
2. When `a < 3 * 2 ^ (a.factorization 2)`, the imprimitive branch is impossible so all
   Fermat-root primes in `S` lie in the primitive subset.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H1_R1

theorem simple_fermat_order_dichotomy {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : p ∣ 2 ^ a + 1) (ha1 : 1 ≤ a) :
    orderOf (2 : ZMod p) ≤ 2 * a ∧
    ((orderOf (2 : ZMod p) = 2 * a ∧ 2 * a ∣ p - 1 ∧ 2 * a + 1 ≤ p) ∨
      (orderOf (2 : ZMod p) < 2 * a ∧
        (orderOf (2 : ZMod p) / 2) ∣ a ∧
        3 * (orderOf (2 : ZMod p) / 2) ≤ a ∧
        p ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1 ∧
        3 * 2 ^ a.factorization 2 ≤ a)) := by
  have : Fact p.Prime := ⟨hp⟩
  have ha0 : a ≠ 0 := by omega
  have hp_ge2 : 2 ≤ p := hp.two_le
  have hcast : ((2 ^ a + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hcast
  have hpow_a : (2 : ZMod p) ^ a = -1 := eq_neg_of_add_eq_zero_left hcast
  have hneg_ne : (-1 : ZMod p) ≠ 1 := by
    intro h
    have h2zero : ((2 : ℕ) : ZMod p) = 0 := by
      have : (2 : ZMod p) = 0 := by linear_combination -h
      simpa using this
    have h2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2zero
    exact hp2 ((Nat.dvd_prime Nat.prime_two).mp h2dvd |>.resolve_left hp.ne_one)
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
    exact hp2 ((Nat.dvd_prime Nat.prime_two).mp h2dvd |>.resolve_left hp.ne_one)
  have hflt : orderOf (2 : ZMod p) ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one h2ne0
  refine ⟨hle_2a, ?_⟩
  rcases eq_or_lt_of_le hle_2a with heq_ord | hlt_ord
  · left
    have h2a_dvd : 2 * a ∣ p - 1 := heq_ord ▸ hflt
    have h2a_le : 2 * a ≤ p - 1 := Nat.le_of_dvd (by omega) h2a_dvd
    exact ⟨heq_ord, h2a_dvd, by omega⟩
  · right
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
    have h3_2v_le : 3 * 2 ^ a.factorization 2 ≤ a :=
      le_trans (Nat.mul_le_mul_left 3 h2v_le_d0) h3d0_le
    have hsq : ((2 : ZMod p) ^ d0) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, hm, pow_orderOf_eq_one]
    have hne1 : (2 : ZMod p) ^ d0 ≠ 1 := by
      intro h1
      have hdvd_d : orderOf (2 : ZMod p) ∣ d0 := orderOf_dvd_iff_pow_eq_one.mpr h1
      rw [← hm] at hdvd_d
      have hle : 2 * d0 ≤ d0 := Nat.le_of_dvd hd0_pos hdvd_d
      omega
    have heq : (2 : ZMod p) ^ d0 = -1 := (sq_eq_one_iff.mp hsq).resolve_left hne1
    have hcast2 : ((2 ^ d0 + 1 : ℕ) : ZMod p) = 0 := by
      push_cast
      rw [heq]
      ring
    have hd_d0 : p ∣ 2 ^ d0 + 1 := (ZMod.natCast_eq_zero_iff _ _).mp hcast2
    exact ⟨hlt_ord, hd0_dvd, h3d0_le, hd_d0, h3_2v_le⟩

/-- Primitive simple Fermat-root primes in `S` for multi-prime cores (`orderOf (2 : ZMod p) = 2 * a`). -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card → 225 ≤ c →
    ∃ M11 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      S.card + ∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2 ≤ a + 1 →
      (S.filter (fun p => p ∣ 2 ^ a + 1 ∧ orderOf (2 : ZMod p) = 2 * a ∧
        2 * a ∣ p - 1 ∧ 2 * a + 1 ≤ p)).card ≤ M11

/-- Imprimitive simple Fermat-root primes in `S` for multi-prime cores (`3 * 2 ^ (a.factorization 2) <= a`). -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card → 225 ≤ c →
    ∃ M12 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      S.card + ∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2 ≤ a + 1 →
      3 * 2 ^ a.factorization 2 ≤ a →
      (S.filter (fun p => p ∣ 2 ^ a + 1 ∧ orderOf (2 : ZMod p) < 2 * a ∧
        (orderOf (2 : ZMod p) / 2) ∣ a ∧ 3 * (orderOf (2 : ZMod p) / 2) ≤ a ∧
        p ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1)).card ≤ M12

theorem main :
    H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1.H1 := by
  intro hH1 hH2 c hc_odd hc_pow hc_card hc225
  obtain ⟨M11, hM11⟩ := hH1 c hc_odd hc_pow hc_card hc225
  obtain ⟨M12, hM12⟩ := hH2 c hc_odd hc_pow hc_card hc225
  refine ⟨M11 + M12, fun a S => ?_⟩
  dsimp only
  intro ha5 hS4 hSub hSprime heq hcard
  set D := S.filter (fun p => p ∣ 2 ^ a + 1 ∧ 2 ^ (a.factorization 2 + 1) ∣ p - 1)
  set S1 := S.filter (fun p => p ∣ 2 ^ a + 1 ∧ orderOf (2 : ZMod p) = 2 * a ∧
    2 * a ∣ p - 1 ∧ 2 * a + 1 ≤ p)
  by_cases h3_2v : 3 * 2 ^ a.factorization 2 ≤ a
  · set S2 := S.filter (fun p => p ∣ 2 ^ a + 1 ∧ orderOf (2 : ZMod p) < 2 * a ∧
      (orderOf (2 : ZMod p) / 2) ∣ a ∧ 3 * (orderOf (2 : ZMod p) / 2) ≤ a ∧
      p ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1)
    have hsub : D ⊆ S1 ∪ S2 := by
      intro p hp
      obtain ⟨hpS, hd, _⟩ := Finset.mem_filter.mp hp
      have hpp : p.Prime := (hSprime p hpS).1
      have hp3 : 3 ≤ p := (Finset.mem_Icc.mp (hSub hpS)).1
      have hp2 : p ≠ 2 := by omega
      obtain ⟨_, hsplit⟩ := simple_fermat_order_dichotomy hpp hp2 hd (by omega)
      rcases hsplit with ⟨hord, h2a, h2ap⟩ | ⟨hlt, hd0, h3d0, hpd0, _⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpS, hd, hord, h2a, h2ap⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hpS, hd, hlt, hd0, h3d0, hpd0⟩)
    calc D.card
        ≤ (S1 ∪ S2).card := Finset.card_le_card hsub
      _ ≤ S1.card + S2.card := Finset.card_union_le S1 S2
      _ ≤ M11 + M12 :=
        add_le_add (hM11 a S ha5 hS4 hSub hSprime heq hcard)
          (hM12 a S ha5 hS4 hSub hSprime heq hcard h3_2v)
  · have hsub : D ⊆ S1 := by
      intro p hp
      obtain ⟨hpS, hd, _⟩ := Finset.mem_filter.mp hp
      have hpp : p.Prime := (hSprime p hpS).1
      have hp3 : 3 ≤ p := (Finset.mem_Icc.mp (hSub hpS)).1
      have hp2 : p ≠ 2 := by omega
      obtain ⟨_, hsplit⟩ := simple_fermat_order_dichotomy hpp hp2 hd (by omega)
      rcases hsplit with ⟨hord, h2a, h2ap⟩ | ⟨_, _, _, _, h3_2v_le⟩
      · exact Finset.mem_filter.mpr ⟨hpS, hd, hord, h2a, h2ap⟩
      · exact absurd h3_2v_le h3_2v
    exact (Finset.card_le_card hsub).trans
      ((hM11 a S ha5 hS4 hSub hSprime heq hcard).trans (Nat.le_add_right M11 M12))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H1_R1
