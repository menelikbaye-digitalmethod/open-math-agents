import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H1_R2_H1_R1
import Mathlib.Tactic

/-!
# Mersenne-pair `clog` threshold, `k ≥ 13` elimination, and common odd order-divisor reduction (`Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R3.H1.R2.H1.R1.H1.R2`)

We reduce `OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H1_R2_H1_R1.H1` (bounding Mersenne-pair
seed primes `p ∣ 2 ^ a + 1` with `q = (1 + p) / 2 ∈ S`, `1 + q = 2 ^ k`, `p + 3 = 2 ^ (k + 1)`)
into two residue-class branches `H1` (`k % 4 = 1`) and `H2` (`k % 4 = 3`, where `(3 : ZMod p)` is a
fourth power modulo `p`) by proving unconditionally inside `main`:

1. **Exact `clog` evaluation & threshold normalization**:
   For `3 ≤ k` and `p + 3 = 2 ^ (k + 1)`, we have `2 ^ k < p ≤ 2 ^ (k + 1)`, so `Nat.clog 2 p = k + 1`
   and `m * 2 ^ (Nat.clog 2 p) < (m + 1) * p ↔ 3 * m < p`.
2. **Unconditional elimination of all small Mersenne exponents `k < 13`**:
   Choosing `m ≥ 1400` forces `4200 < p = 2 ^ (k + 1) - 3`, hence `2 ^ 12 < 2 ^ (k + 1)` and `13 ≤ k`
   (since `k` is prime, `k ≠ 12`).
3. **Nontrivial odd common order divisor `3 ≤ Nat.gcd (2 ^ (k - 1) - 1) (a / 2)`**:
   Since `p ∣ 2 ^ a + 1` with `a % 4 = 2` (`Odd (a / 2)`) and `p - 1 = 4 * (2 ^ (k - 1) - 1)`, the
   multiplicative order `d = orderOf (2 : ZMod p)` satisfies `d = 4 * r` with `Odd r`, `3 ≤ r`,
   `r ∣ 2 ^ (k - 1) - 1`, and `r ∣ a / 2`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H1_R2_H1_R1_H1_R2

open Finset
open scoped Classical

lemma clog_mersenne_double {p k : ℕ} (hk : 3 ≤ k) (hp : p + 3 = 2 ^ (k + 1)) :
    Nat.clog 2 p = k + 1 := by
  have h2k_ge8 : 8 ≤ 2 ^ k :=
    calc
      8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have hp_gt : 2 ^ k < p := by
    have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    omega
  have hp_le : p ≤ 2 ^ (k + 1) := by omega
  have hle : Nat.clog 2 p ≤ k + 1 := (Nat.clog_le_iff_le_pow (by decide)).mpr hp_le
  have hgt : ¬ Nat.clog 2 p ≤ k := by
    rw [Nat.clog_le_iff_le_pow (by decide)]
    omega
  omega

lemma common_odd_order_divisor {p k a : ℕ} (hp_prime : p.Prime) (hk13 : 13 ≤ k)
    (hp_eq : p + 3 = 2 ^ (k + 1)) (hseed : p ∣ 2 ^ a + 1) (ha_mod : a % 4 = 2) :
    3 ≤ Nat.gcd (2 ^ (k - 1) - 1) (a / 2) := by
  let : Fact p.Prime := ⟨hp_prime⟩
  have h2k1 : 4096 ≤ 2 ^ (k - 1) :=
    calc
      4096 = 2 ^ 12 := by norm_num
      _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hp_gt : 16380 < p := by
    have : 2 ^ (k + 1) = 4 * 2 ^ (k - 1) := by
      have hk_eq : k + 1 = (k - 1) + 2 := by omega
      rw [hk_eq, pow_add]
      ring
    omega
  have hp_sub1 : p - 1 = 4 * (2 ^ (k - 1) - 1) := by
    have : 2 ^ (k + 1) = 4 * 2 ^ (k - 1) := by
      have hk_eq : k + 1 = (k - 1) + 2 := by omega
      rw [hk_eq, pow_add]
      ring
    omega
  have h2ne0 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h0)
    have := Nat.le_of_dvd (by decide) hdvd2
    omega
  have h1ne_neg1 : (1 : ZMod p) ≠ -1 := by
    intro heq
    apply h2ne0
    linear_combination heq
  have hz : (2 : ZMod p) ^ a = -1 := by
    have h0 := (ZMod.natCast_eq_zero_iff (2 ^ a + 1) p).mpr hseed
    push_cast at h0
    linear_combination h0
  have hz2 : (2 : ZMod p) ^ (2 * a) = 1 := by
    rw [mul_comm, pow_mul, hz]
    ring
  let d := orderOf (2 : ZMod p)
  have hd_dvd_2a : d ∣ 2 * a := orderOf_dvd_iff_pow_eq_one.mpr hz2
  have hd_not_dvd_a : ¬ d ∣ a := by
    rw [orderOf_dvd_iff_pow_eq_one, hz]
    exact h1ne_neg1.symm
  have ha_eq : a = 2 * (a / 2) := by omega
  have ha2_odd : Odd (a / 2) := Nat.odd_iff.mpr (by omega)
  have h4_dvd_d : 4 ∣ d := by
    by_contra hnot4
    have hd_cop4 : d / Nat.gcd d 4 ∣ a / 2 := by
      have hd_4a2 : d ∣ 4 * (a / 2) := by rwa [ha_eq, ← mul_assoc] at hd_dvd_2a
      have hg_pos : 0 < Nat.gcd d 4 := Nat.gcd_pos_of_pos_right d (by decide)
      have hcop : Nat.Coprime (d / Nat.gcd d 4) (4 / Nat.gcd d 4) :=
        Nat.coprime_div_gcd_div_gcd hg_pos
      have hmul : (d / Nat.gcd d 4) * Nat.gcd d 4 = d := Nat.div_mul_cancel (Nat.gcd_dvd_left d 4)
      have hmul4 : (4 / Nat.gcd d 4) * Nat.gcd d 4 = 4 := Nat.div_mul_cancel (Nat.gcd_dvd_right d 4)
      obtain ⟨t, ht⟩ := hd_4a2
      have hdiv_step : (d / Nat.gcd d 4) * (Nat.gcd d 4 * t) =
          ((4 / Nat.gcd d 4) * (a / 2)) * Nat.gcd d 4 := by
        calc
          (d / Nat.gcd d 4) * (Nat.gcd d 4 * t) = ((d / Nat.gcd d 4) * Nat.gcd d 4) * t := by ring
          _ = d * t := by rw [hmul]
          _ = 4 * (a / 2) := ht.symm
          _ = ((4 / Nat.gcd d 4) * Nat.gcd d 4) * (a / 2) := by rw [hmul4]
          _ = ((4 / Nat.gcd d 4) * (a / 2)) * Nat.gcd d 4 := by ring
      have hdiv2 : (d / Nat.gcd d 4) * t = (4 / Nat.gcd d 4) * (a / 2) := by
        have hstep2 : Nat.gcd d 4 * ((d / Nat.gcd d 4) * t) =
            Nat.gcd d 4 * ((4 / Nat.gcd d 4) * (a / 2)) := by
          linear_combination hdiv_step
        exact Nat.eq_of_mul_eq_mul_left hg_pos hstep2
      exact hcop.dvd_of_dvd_mul_left ⟨t, hdiv2.symm⟩
    have hg_le2 : Nat.gcd d 4 = 1 ∨ Nat.gcd d 4 = 2 := by
      have hg_pos : 0 < Nat.gcd d 4 := Nat.gcd_pos_of_pos_right d (by decide)
      have hg4 : Nat.gcd d 4 ∣ 4 := Nat.gcd_dvd_right d 4
      have hg_le : Nat.gcd d 4 ≤ 4 := Nat.le_of_dvd (by decide) hg4
      have hg_ne4 : Nat.gcd d 4 ≠ 4 := fun he4 => hnot4 (he4 ▸ Nat.gcd_dvd_left d 4)
      have hg_ne3 : Nat.gcd d 4 ≠ 3 := by intro he3; rw [he3] at hg4; omega
      omega
    have hd_dvd_a : d ∣ a := by
      have hmul : (d / Nat.gcd d 4) * Nat.gcd d 4 = d := Nat.div_mul_cancel (Nat.gcd_dvd_left d 4)
      rw [ha_eq, ← hmul]
      rcases hg_le2 with hg1 | hg2
      · rw [hg1] at hd_cop4 ⊢
        rw [mul_one]
        exact dvd_mul_of_dvd_right hd_cop4 2
      · rw [hg2] at hd_cop4 ⊢
        rw [mul_comm _ 2]
        exact mul_dvd_mul_left 2 hd_cop4
    exact hd_not_dvd_a hd_dvd_a
  obtain ⟨r, hr_eq⟩ := h4_dvd_d
  have hr_dvd_a2 : r ∣ a / 2 := by
    have hd_4a2 : 4 * r ∣ 4 * (a / 2) := by
      have : 2 * a = 4 * (a / 2) := by omega
      rwa [← hr_eq, ← this]
    exact (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) hd_4a2)
  have hd_dvd_p1 : d ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one h2ne0
  have hr_dvd_k : r ∣ 2 ^ (k - 1) - 1 := by
    rw [hr_eq, hp_sub1] at hd_dvd_p1
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) hd_dvd_p1
  have hr_dvd_gcd : r ∣ Nat.gcd (2 ^ (k - 1) - 1) (a / 2) := Nat.dvd_gcd hr_dvd_k hr_dvd_a2
  have hg_pos : 0 < Nat.gcd (2 ^ (k - 1) - 1) (a / 2) :=
    Nat.gcd_pos_of_pos_left _ (by omega)
  have hr_le_gcd : r ≤ Nat.gcd (2 ^ (k - 1) - 1) (a / 2) := Nat.le_of_dvd hg_pos hr_dvd_gcd
  have hr_odd : Odd r := ha2_odd.of_dvd_nat hr_dvd_a2
  have hr_ne1 : r ≠ 1 := by
    intro hr1
    have hd4 : d = 4 := by rw [hr_eq, hr1, mul_one]
    have hpow4 : (2 : ZMod p) ^ 4 = 1 := by
      rw [← hd4]
      exact pow_orderOf_eq_one (2 : ZMod p)
    have h15_0 : ((15 : ℕ) : ZMod p) = 0 := by
      push_cast
      linear_combination hpow4
    have hp15 : p ∣ 15 := (ZMod.natCast_eq_zero_iff 15 p).mp h15_0
    have := Nat.le_of_dvd (by decide : 0 < 15) hp15
    omega
  obtain ⟨t, ht⟩ := hr_odd
  omega

lemma fourth_pow_three_of_k_mod4_3 {p k : ℕ} (hk : k % 4 = 3) (hp_eq : p + 3 = 2 ^ (k + 1)) :
    ∃ x : ZMod p, x ^ 4 = 3 := by
  refine ⟨(2 : ZMod p) ^ ((k + 1) / 4), ?_⟩
  have hk4 : 4 * ((k + 1) / 4) = k + 1 := by omega
  have hcast : ((p + 3 : ℕ) : ZMod p) = ((2 ^ (k + 1) : ℕ) : ZMod p) := by rw [hp_eq]
  push_cast at hcast
  simp only [ZMod.natCast_self, zero_add] at hcast
  rw [← pow_mul, mul_comm, hk4, ← hcast]

/-- Branch `k % 4 = 1` (`13 ≤ k`, `3 * m < p`, and `3 ≤ Nat.gcd (2 ^ (k - 1) - 1) (a / 2)`). -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ m K : ℕ, 0 < m ∧ ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → a % 4 = 2 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun p => let q := (1 + p) / 2
        p ∣ 2 ^ a + 1 ∧ p % 12 = 1 ∧ 3 * m < p ∧ q.Prime ∧ q ∈ S ∧
        ∃ k : ℕ, k.Prime ∧ 13 ≤ k ∧ k % 4 = 1 ∧ 1 + q = 2 ^ k ∧ p + 3 = 2 ^ (k + 1) ∧
          3 ≤ Nat.gcd (2 ^ (k - 1) - 1) (a / 2))).card ≤ K

/-- Branch `k % 4 = 3` (`19 ≤ k`, `3 * m < p`, `(3 : ZMod p)` is a fourth power modulo `p`, and
`3 ≤ Nat.gcd (2 ^ (k - 1) - 1) (a / 2)`). -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ m K : ℕ, 0 < m ∧ ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → a % 4 = 2 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun p => let q := (1 + p) / 2
        p ∣ 2 ^ a + 1 ∧ p % 12 = 1 ∧ 3 * m < p ∧ q.Prime ∧ q ∈ S ∧
        (∃ x : ZMod p, x ^ 4 = 3) ∧
        ∃ k : ℕ, k.Prime ∧ 13 ≤ k ∧ k % 4 = 3 ∧ 1 + q = 2 ^ k ∧ p + 3 = 2 ^ (k + 1) ∧
          3 ≤ Nat.gcd (2 ^ (k - 1) - 1) (a / 2))).card ≤ K

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H1_R2_H1_R1.H1 := by
  intro h1 h2 c hcodd hpow
  obtain ⟨m1, K1, hm1, hK1⟩ := h1 c hcodd hpow
  obtain ⟨m2, K2, hm2, hK2⟩ := h2 c hcodd hpow
  let m := max 1400 (max m1 m2)
  refine ⟨m, K1 + K2, by positivity, fun a S ha5 ha_ev hScard hSsub hSpr hbal => ?_⟩
  by_cases ha_mod : a % 4 = 2
  · have hb1 := hK1 a S ha5 ha_mod hScard hSsub hSpr hbal
    have hb2 := hK2 a S ha5 ha_mod hScard hSsub hSpr hbal
    let F1 := S.filter (fun p => let q := (1 + p) / 2
      p ∣ 2 ^ a + 1 ∧ p % 12 = 1 ∧ 3 * m1 < p ∧ q.Prime ∧ q ∈ S ∧
      ∃ k : ℕ, k.Prime ∧ 13 ≤ k ∧ k % 4 = 1 ∧ 1 + q = 2 ^ k ∧ p + 3 = 2 ^ (k + 1) ∧
        3 ≤ Nat.gcd (2 ^ (k - 1) - 1) (a / 2))
    let F2 := S.filter (fun p => let q := (1 + p) / 2
      p ∣ 2 ^ a + 1 ∧ p % 12 = 1 ∧ 3 * m2 < p ∧ q.Prime ∧ q ∈ S ∧
      (∃ x : ZMod p, x ^ 4 = 3) ∧
      ∃ k : ℕ, k.Prime ∧ 13 ≤ k ∧ k % 4 = 3 ∧ 1 + q = 2 ^ k ∧ p + 3 = 2 ^ (k + 1) ∧
        3 ≤ Nat.gcd (2 ^ (k - 1) - 1) (a / 2))
    have hsub : S.filter (fun p => let q := (1 + p) / 2
        (p ∣ 2 ^ a + 1 ∧ p % 12 = 1 ∧ m * 2 ^ (Nat.clog 2 p) < (m + 1) * p ∧
          ((1 + p).primeFactorsList.map (Nat.clog 2)).sum = Nat.clog 2 p ∧ ((1 + p) / 2).Prime) ∧
        q ∈ S ∧ ((1 + q).primeFactorsList.map (Nat.clog 2)).sum = Nat.clog 2 q ∧
        ∃ k : ℕ, k.Prime ∧ 3 ≤ k ∧ 1 + q = 2 ^ k ∧ p + 3 = 2 ^ (k + 1) ∧ a % 4 = 2) ⊆
        F1 ∪ F2 := by
      intro p hp
      obtain ⟨hpS, ⟨hp_seed, hp12, hm_ineq, _, hq_prime⟩, hqS, _, ⟨k, hkp, hk3, hq_eq, hp_eq, _⟩⟩ :=
        mem_filter.mp hp
      have hclog : Nat.clog 2 p = k + 1 := clog_mersenne_double hk3 hp_eq
      rw [hclog, ← hp_eq] at hm_ineq
      have h3m_lt : 3 * m < p := by linarith
      have hm1_le : m1 ≤ m := le_trans (le_max_left m1 m2) (le_max_right 1400 _)
      have hm2_le : m2 ≤ m := le_trans (le_max_right m1 m2) (le_max_right 1400 _)
      have hm1400 : 1400 ≤ m := le_max_left 1400 _
      have hp_gt_4200 : 4200 < p := by omega
      have hk13 : 13 ≤ k := by
        by_contra hk_lt
        have hk_le12 : k ≤ 12 := by omega
        have hk_ne12 : k ≠ 12 := by
          rintro rfl
          norm_num at hkp
        have hk_le11 : k ≤ 11 := by omega
        have hpow_le : 2 ^ (k + 1) ≤ 2 ^ 12 := Nat.pow_le_pow_right (by decide) (by omega)
        norm_num at hpow_le
        omega
      have hgcd : 3 ≤ Nat.gcd (2 ^ (k - 1) - 1) (a / 2) :=
        common_odd_order_divisor (hSpr p hpS).1 hk13 hp_eq hp_seed ha_mod
      have hk_odd : Odd k := hkp.odd_of_ne_two (by omega)
      have hk_mod4 : k % 4 = 1 ∨ k % 4 = 3 := by
        have := Nat.odd_iff.mp hk_odd
        omega
      rcases hk_mod4 with hk1 | hk3m
      · exact mem_union_left F2 (mem_filter.mpr ⟨hpS, hp_seed, hp12, by omega, hq_prime, hqS,
          ⟨k, hkp, hk13, hk1, hq_eq, hp_eq, hgcd⟩⟩)
      · exact mem_union_right F1 (mem_filter.mpr ⟨hpS, hp_seed, hp12, by omega, hq_prime, hqS,
          fourth_pow_three_of_k_mod4_3 hk3m hp_eq,
          ⟨k, hkp, hk13, hk3m, hq_eq, hp_eq, hgcd⟩⟩)
    calc
      _ ≤ (F1 ∪ F2).card := card_le_card hsub
      _ ≤ F1.card + F2.card := card_union_le F1 F2
      _ ≤ K1 + K2 := Nat.add_le_add hb1 hb2
  · have hemp : S.filter (fun p => let q := (1 + p) / 2
        (p ∣ 2 ^ a + 1 ∧ p % 12 = 1 ∧ m * 2 ^ (Nat.clog 2 p) < (m + 1) * p ∧
          ((1 + p).primeFactorsList.map (Nat.clog 2)).sum = Nat.clog 2 p ∧ ((1 + p) / 2).Prime) ∧
        q ∈ S ∧ ((1 + q).primeFactorsList.map (Nat.clog 2)).sum = Nat.clog 2 q ∧
        ∃ k : ℕ, k.Prime ∧ 3 ≤ k ∧ 1 + q = 2 ^ k ∧ p + 3 = 2 ^ (k + 1) ∧ a % 4 = 2) = ∅ := by
      simp [ha_mod]
    rw [hemp, card_empty]
    omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H1_R2_H1_R1_H1_R2
