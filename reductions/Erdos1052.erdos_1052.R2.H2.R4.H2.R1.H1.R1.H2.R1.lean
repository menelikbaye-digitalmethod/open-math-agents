import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H1_R1
import Mathlib

/-!
Exact quotient cancellation and prime/composite structural split for
Erdos1052.erdos_1052.R2.H2.R4.H2.R1.H1.R1.H2:

1. For every fixed k, j, B and every odd prime p > max 6 (max B (2^(2^k) + 1)),
   set x := (2^((2^k) * p) + 1) / (2^(2^k) + 1). Cancelling 2^(2^k) + 1 and 2^(2^k + 1)
   from the integer product equation yields
     x * prod_{q | d} (1 + q)^v_q(d) = 2^(j + 2^k * p - (2^k + 1)) * d.
2. Since x is odd, x | d unconditionally. Write d = x * m with Odd m.
   Every prime factor q | x satisfies 2 * p | q - 1, hence q > B, so B.factorization q = 0.
   The multiplicity bound d.factorization q <= 1 + B.factorization q = 1 forces Squarefree x,
   d.factorization q = 1 for all q | x, and Nat.Coprime x m.
3. Splitting prod_{q | d} = (prod_{q | x} (1 + q)) * (prod_{q | m} (1 + q)^v_q(m)) and
   cancelling x from both sides yields the reduced Diophantine equation with no x on the RHS:
     (prod_{q | x} (1 + q)) * (prod_{q | m} (1 + q)^v_q(m)) = 2^(j + 2^k * p - (2^k + 1)) * m,
   together with shifted-divisor bounds sum_{q | x} (1 + q).factorization r <= m.factorization r.
4. Splitting on primality of x and eliminating k = 1 in the prime case via Sophie Germain gives:
   - H1 (x prime, k = 0): Wagstaff primes with 1 + x = 4 * ((2^(p - 2) + 1) / 3), reducing
     further to ((2^(p - 2) + 1) / 3) * prod_{q | m} (1 + q)^v_q(m) = 2^(j + p - 4) * m
     and ((2^(p - 2) + 1) / 3) | m;
   - H2 (x prime, k >= 2): prime generalized Wagstaff quotients with the cancelled equation;
   - H3 (x composite): squarefree composite x with 2 <= x.primeFactors.card, Nat.Coprime x m,
     and the cancelled product equation.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H1_R1_H2_R1

/-- Case k = 0 with x_p = (2^p + 1) / 3 prime: cancelling x_p and the factor 4 from
1 + x_p = 4 * ((2^(p - 2) + 1) / 3) reduces the equation to the odd cofactor m. -/
def H1 : Prop :=
  ∀ j B : ℕ, {p : ℕ | p.Prime ∧ Odd p ∧ 7 ≤ p ∧
    Nat.Prime ((2 ^ p + 1) / 3) ∧
    ∃ m : ℕ, Odd m ∧ Nat.Coprime ((2 ^ p + 1) / 3) m ∧
      (2 ^ (p - 2) + 1) / 3 ∣ m ∧
      (∀ r ∈ m.primeFactors, m.factorization r ≤ 1 + B.factorization r) ∧
      ((2 ^ (p - 2) + 1) / 3) * (∏ q ∈ m.primeFactors, (1 + q) ^ m.factorization q) =
        2 ^ (j + p - 4) * m}.Finite

/-- Case k >= 2 with x_p = (2^((2^k) * p) + 1) / (2^(2^k) + 1) prime (k = 1 is eliminated
unconditionally by Sophie Germain): cancelled equation for the coprime odd cofactor m. -/
def H2 : Prop :=
  ∀ k j B : ℕ, 2 ≤ k →
    {p : ℕ | p.Prime ∧ Odd p ∧ 7 ≤ p ∧ ¬ p ∣ 2 ^ (2 ^ k : ℕ) + 1 ∧
      let x := (2 ^ ((2 ^ k) * p) + 1) / (2 ^ (2 ^ k : ℕ) + 1)
      Nat.Prime x ∧ 2 * p ∣ x - 1 ∧
      ∃ m : ℕ, Odd m ∧ Nat.Coprime x m ∧
        (∀ r ∈ m.primeFactors, m.factorization r ≤ 1 + B.factorization r) ∧
        (1 + x) * (∏ q ∈ m.primeFactors, (1 + q) ^ m.factorization q) =
          2 ^ (j + (2 ^ k) * p - (2 ^ k + 1)) * m}.Finite

/-- Composite case (all k >= 0): squarefree composite x_p with at least two prime factors
(all 1 mod 2*p), coprime odd cofactor m, shifted-divisor bounds, and cancelled equation. -/
def H3 : Prop :=
  ∀ k j B : ℕ,
    {p : ℕ | p.Prime ∧ Odd p ∧ 7 ≤ p ∧ ¬ p ∣ 2 ^ (2 ^ k : ℕ) + 1 ∧
      let x := (2 ^ ((2 ^ k) * p) + 1) / (2 ^ (2 ^ k : ℕ) + 1)
      Squarefree x ∧ 2 ≤ x.primeFactors.card ∧
      (∀ q ∈ x.primeFactors, 2 * p ∣ q - 1) ∧
      ∃ m : ℕ, Odd m ∧ Nat.Coprime x m ∧
        (∀ r ∈ m.primeFactors, m.factorization r ≤ 1 + B.factorization r) ∧
        (∀ r, Nat.Prime r → r ≠ 2 →
          (∑ q ∈ x.primeFactors, (1 + q).factorization r) ≤ m.factorization r) ∧
        (∏ q ∈ x.primeFactors, (1 + q)) *
          (∏ q ∈ m.primeFactors, (1 + q) ^ m.factorization q) =
          2 ^ (j + (2 ^ k) * p - (2 ^ k + 1)) * m}.Finite

theorem base_dvd_pow_add_one {a p : ℕ} (hp : Odd p) :
    a + 1 ∣ a ^ p + 1 := by
  simpa only [one_pow] using hp.nat_add_dvd_pow_add_pow a 1

theorem quot_odd {k p : ℕ} (hp : Odd p) :
    Odd ((2 ^ ((2 ^ k) * p) + 1) / (2 ^ (2 ^ k : ℕ) + 1)) := by
  have hdvd : 2 ^ (2 ^ k : ℕ) + 1 ∣ 2 ^ ((2 ^ k) * p) + 1 := by
    rw [pow_mul]
    exact base_dvd_pow_add_one hp
  have hmul : (2 ^ (2 ^ k : ℕ) + 1) *
      ((2 ^ ((2 ^ k) * p) + 1) / (2 ^ (2 ^ k : ℕ) + 1)) = 2 ^ ((2 ^ k) * p) + 1 :=
    Nat.mul_div_cancel' hdvd
  have hodd_rhs : Odd (2 ^ ((2 ^ k) * p) + 1) := by
    have hpos : 1 ≤ (2 ^ k) * p := Nat.mul_pos (Nat.one_le_two_pow) (by obtain ⟨t, rfl⟩ := hp; omega)
    refine ⟨2 ^ ((2 ^ k) * p - 1), ?_⟩
    have hpow : 2 ^ ((2 ^ k) * p) = 2 * 2 ^ ((2 ^ k) * p - 1) := by
      conv_lhs => rw [show (2 ^ k) * p = ((2 ^ k) * p - 1) + 1 by omega, pow_succ']
    omega
  rw [← hmul] at hodd_rhs
  exact (Nat.odd_mul.mp hodd_rhs).2

theorem quot_gt_one {k p : ℕ} (hp : Odd p) (hp3 : 3 ≤ p) :
    1 < (2 ^ ((2 ^ k) * p) + 1) / (2 ^ (2 ^ k : ℕ) + 1) := by
  have hdvd : 2 ^ (2 ^ k : ℕ) + 1 ∣ 2 ^ ((2 ^ k) * p) + 1 := by
    rw [pow_mul]
    exact base_dvd_pow_add_one hp
  have hmul := Nat.mul_div_cancel' hdvd
  have hlt : 2 ^ (2 ^ k : ℕ) + 1 < 2 ^ ((2 ^ k) * p) + 1 := by
    have hexp : 2 ^ k < (2 ^ k) * p := lt_mul_of_one_lt_right Nat.one_le_two_pow (by omega)
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) hexp
    omega
  by_contra hle
  push Not at hle
  have hle' : (2 ^ (2 ^ k : ℕ) + 1) * ((2 ^ ((2 ^ k) * p) + 1) / (2 ^ (2 ^ k : ℕ) + 1)) ≤
      (2 ^ (2 ^ k : ℕ) + 1) * 1 := Nat.mul_le_mul_left _ hle
  omega

theorem prime_factor_dvd_sub_one {k p q : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hp_ndvd : ¬ p ∣ 2 ^ (2 ^ k : ℕ) + 1)
    (hq : q ∈ ((2 ^ ((2 ^ k) * p) + 1) / (2 ^ (2 ^ k : ℕ) + 1)).primeFactors) :
    2 * p ∣ q - 1 := by
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq_dvd_x : q ∣ (2 ^ ((2 ^ k) * p) + 1) / (2 ^ (2 ^ k : ℕ) + 1) :=
    Nat.dvd_of_mem_primeFactors hq
  have hbase_dvd : 2 ^ (2 ^ k : ℕ) + 1 ∣ 2 ^ ((2 ^ k) * p) + 1 := by
    rw [pow_mul]
    exact base_dvd_pow_add_one hp_odd
  have hmul_x : (2 ^ (2 ^ k : ℕ) + 1) *
      ((2 ^ ((2 ^ k) * p) + 1) / (2 ^ (2 ^ k : ℕ) + 1)) = 2 ^ ((2 ^ k) * p) + 1 :=
    Nat.mul_div_cancel' hbase_dvd
  have hq_odd : Odd q := by
    have hxodd := quot_odd (k := k) hp_odd
    obtain ⟨t, ht⟩ := hq_dvd_x
    rw [ht] at hxodd
    exact (Nat.odd_mul.mp hxodd).1
  have hq_ndvd_base : ¬ q ∣ 2 ^ (2 ^ k : ℕ) + 1 := by
    intro hqb
    have hq_dvd_p : q ∣ p := by
      have : Fact q.Prime := ⟨hqp⟩
      set B := 2 ^ (2 ^ k : ℕ)
      have hBmod : (B : ZMod q) = -1 := by
        have h0 : ((B + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hqb
        push_cast at h0
        linear_combination h0
      have hsum : ∀ n : ℕ, (B + 1) * (∑ i ∈ Finset.range n, B ^ i * (-1 : ℤ) ^ (n - 1 - i)) =
          (B : ℤ) ^ n - (-1 : ℤ) ^ n := by
        intro n
        have hgeom := geom_sum₂_mul (B : ℤ) (-1 : ℤ) n
        have : (B : ℤ) - (-1 : ℤ) = (B : ℤ) + 1 := by ring
        rw [this] at hgeom
        linarith [mul_comm ((B : ℤ) + 1) (∑ i ∈ Finset.range n, (B : ℤ) ^ i * (-1 : ℤ) ^ (n - 1 - i))]
      have hodd_neg : (-1 : ℤ) ^ p = -1 := Odd.neg_one_pow hp_odd
      have hsum_eq : (∑ i ∈ Finset.range p, (B : ℤ) ^ i * (-1 : ℤ) ^ (p - 1 - i)) =
          (((2 ^ ((2 ^ k) * p) + 1) / (2 ^ (2 ^ k : ℕ) + 1) : ℕ) : ℤ) := by
        apply mul_left_cancel₀ (show ((B : ℤ) + 1) ≠ 0 by positivity)
        have hmul_B : (B + 1) * ((2 ^ ((2 ^ k) * p) + 1) / (2 ^ (2 ^ k : ℕ) + 1)) = B ^ p + 1 := by
          rw [hmul_x, pow_mul]
        have hz : ((B : ℤ) + 1) * (((2 ^ ((2 ^ k) * p) + 1) / (2 ^ (2 ^ k : ℕ) + 1) : ℕ) : ℤ) =
            (B : ℤ) ^ p + 1 := by
          exact_mod_cast hmul_B
        rw [hsum p, hodd_neg]
        linarith
      have hq_dvd_sum : (q : ℤ) ∣ ∑ i ∈ Finset.range p, (B : ℤ) ^ i * (-1 : ℤ) ^ (p - 1 - i) := by
        rw [hsum_eq]
        exact_mod_cast hq_dvd_x
      have hcast0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hq_dvd_sum
      have hterm : ∀ i ∈ Finset.range p,
          ((B : ZMod q) ^ i * (-1 : ZMod q) ^ (p - 1 - i)) = 1 := by
        intro i hi
        have hip : i < p := Finset.mem_range.mp hi
        rw [hBmod, ← pow_add, show i + (p - 1 - i) = p - 1 by omega]
        have hev : Even (p - 1) := by obtain ⟨t, rfl⟩ := hp_odd; exact ⟨t, by omega⟩
        exact Even.neg_one_pow hev
      have hsum_p : (p : ZMod q) = 0 := by
        push_cast at hcast0
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hcast0
        exact hcast0
      exact (ZMod.natCast_eq_zero_iff p q).mp hsum_p
    have hqp_eq : q = p := (Nat.prime_dvd_prime_iff_eq hqp hp).mp hq_dvd_p
    exact hp_ndvd (hqp_eq ▸ hqb)
  have : Fact q.Prime := ⟨hqp⟩
  set B := 2 ^ (2 ^ k : ℕ)
  have hBpow : (B : ZMod q) ^ p = -1 := by
    have hq_dvd_num : q ∣ B ^ p + 1 := by
      have : B ^ p + 1 = 2 ^ ((2 ^ k) * p) + 1 := by rw [← pow_mul]
      rw [this, ← hmul_x]
      exact dvd_mul_of_dvd_right hq_dvd_x _
    have h0 : ((B ^ p + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hq_dvd_num
    push_cast at h0
    linear_combination h0
  have hnegB_ne1 : (- (B : ZMod q)) ≠ 1 := by
    intro h
    have h0 : ((B + 1 : ℕ) : ZMod q) = 0 := by
      push_cast
      linear_combination -h
    exact hq_ndvd_base ((ZMod.natCast_eq_zero_iff _ q).mp h0)
  have hnegB_pow : (- (B : ZMod q)) ^ p = 1 := by
    rw [neg_pow, Odd.neg_one_pow hp_odd, hBpow]
    ring
  have hnegB_ne0 : (- (B : ZMod q)) ≠ 0 := by
    intro h0
    rw [h0, zero_pow hp.ne_zero] at hnegB_pow
    exact zero_ne_one hnegB_pow
  have hord : orderOf (- (B : ZMod q)) = p := by
    have hdvd_p : orderOf (- (B : ZMod q)) ∣ p := orderOf_dvd_of_pow_eq_one hnegB_pow
    rcases hp.eq_one_or_self_of_dvd _ hdvd_p with h1 | hp_eq
    · exact absurd (orderOf_eq_one_iff.mp h1) hnegB_ne1
    · exact hp_eq
  have hp_dvd : p ∣ q - 1 := by
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hnegB_ne0)
  have h2_dvd : 2 ∣ q - 1 := by
    obtain ⟨t, ht⟩ := hq_odd
    exact ⟨t, by omega⟩
  have hcop2p : Nat.Coprime 2 p := by
    rw [Nat.coprime_comm]
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr hp_odd.not_two_dvd_nat).symm
  exact hcop2p.mul_dvd_of_dvd_of_dvd h2_dvd hp_dvd

theorem sophie_germain_not_prime {p : ℕ} (hp_odd : Odd p) (hp5 : 5 ≤ p) :
    ¬ Nat.Prime ((2 ^ (2 * p) + 1) / 5) := by
  obtain ⟨m, rfl⟩ := hp_odd
  have hm2 : 2 ≤ m := by omega
  have hpow_le : 2 ^ (m + 1) ≤ 2 ^ (2 * m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  let a := 2 ^ (2 * m + 1) - 2 ^ (m + 1) + 1
  let b := 2 ^ (2 * m + 1) + 2 ^ (m + 1) + 1
  have hab : a * b = 2 ^ (2 * (2 * m + 1)) + 1 := by
    have h1 : 2 ^ (2 * (2 * m + 1)) = (2 ^ (2 * m + 1)) ^ 2 := by rw [mul_comm, pow_mul]
    have h2 : 2 * 2 ^ (2 * m + 1) = (2 ^ (m + 1)) ^ 2 := by
      rw [← pow_succ', ← pow_mul]
      congr 1
      omega
    dsimp only [a, b]
    zify [hpow_le] at h1 h2 ⊢
    linear_combination h1 - h2
  have h5_dvd : 5 ∣ 2 ^ (2 * (2 * m + 1)) + 1 := by
    rw [pow_mul, show (2 : ℕ) ^ 2 = 4 by decide]
    exact base_dvd_pow_add_one ⟨m, rfl⟩
  have h5_ab : 5 ∣ a * b := hab ▸ h5_dvd
  have hgap : 4 * 2 ^ (m + 1) ≤ 2 ^ (2 * m + 1) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h2m1_ge : 8 ≤ 2 ^ (m + 1) :=
    (by decide : 8 = 2 ^ 3) ▸ Nat.pow_le_pow_right (by decide) (by omega)
  have ha_ge : 10 ≤ a := by dsimp only [a]; omega
  have hb_ge : 10 ≤ b := by dsimp only [b]; omega
  rcases (by decide : Nat.Prime 5).dvd_mul.mp h5_ab with h5a | h5b
  · have hq : (2 ^ (2 * (2 * m + 1)) + 1) / 5 = (a / 5) * b := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5)
      rw [Nat.mul_div_cancel' h5_dvd, ← mul_assoc, Nat.mul_div_cancel' h5a, hab]
    rw [hq]
    exact Nat.not_prime_mul (by omega) (by omega)
  · have hq : (2 ^ (2 * (2 * m + 1)) + 1) / 5 = a * (b / 5) := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5)
      rw [Nat.mul_div_cancel' h5_dvd, ← mul_left_comm, Nat.mul_div_cancel' h5b, hab]
    rw [hq]
    exact Nat.not_prime_mul (by omega) (by omega)

theorem wagstaff_succ_eq {p : ℕ} (hp_odd : Odd p) (hp5 : 5 ≤ p) :
    1 + (2 ^ p + 1) / 3 = 4 * ((2 ^ (p - 2) + 1) / 3) := by
  have hp2_odd : Odd (p - 2) := by
    obtain ⟨m, rfl⟩ := hp_odd
    exact ⟨m - 1, by omega⟩
  have h3p : 3 ∣ 2 ^ p + 1 := base_dvd_pow_add_one hp_odd
  have h3p2 : 3 ∣ 2 ^ (p - 2) + 1 := base_dvd_pow_add_one hp2_odd
  have hpow : 2 ^ p = 4 * 2 ^ (p - 2) := by
    conv_lhs => rw [show p = 2 + (p - 2) by omega, pow_add]
    norm_num
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
  rw [mul_add, mul_one, Nat.mul_div_cancel' h3p, mul_left_comm, Nat.mul_div_cancel' h3p2, hpow]
  ring

theorem prod_succ_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : Nat.Coprime a b) :
    (∏ q ∈ (a * b).primeFactors, (1 + q) ^ (a * b).factorization q) =
      (∏ q ∈ a.primeFactors, (1 + q) ^ a.factorization q) *
        (∏ q ∈ b.primeFactors, (1 + q) ^ b.factorization q) := by
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union hcop.disjoint_primeFactors]
  congr 1
  · refine Finset.prod_congr rfl fun q hq => ?_
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply]
    have hqb : b.factorization q = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun hd =>
        (Finset.disjoint_left.mp hcop.disjoint_primeFactors hq)
          (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq, hd, hb⟩)
    rw [hqb, add_zero]
  · refine Finset.prod_congr rfl fun q hq => ?_
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply]
    have hqa : a.factorization q = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun hd =>
        (Finset.disjoint_right.mp hcop.disjoint_primeFactors hq)
          (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq, hd, ha⟩)
    rw [hqa, zero_add]

theorem two_le_card_of_squarefree_not_prime {x : ℕ} (hsq : Squarefree x)
    (hnp : ¬ x.Prime) (hx2 : 2 ≤ x) : 2 ≤ x.primeFactors.card := by
  by_contra hlt
  have hle1 : x.primeFactors.card ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
  · have hemp : x.primeFactors = ∅ := Finset.card_eq_zero.mp h0
    have hprod := Nat.prod_primeFactors_of_squarefree hsq
    rw [hemp, Finset.prod_empty] at hprod
    omega
  · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp h1
    have hp_mem : p ∈ x.primeFactors := by rw [hp_eq]; exact Finset.mem_singleton_self p
    have hprod := Nat.prod_primeFactors_of_squarefree hsq
    rw [hp_eq, Finset.prod_singleton] at hprod
    exact hnp (hprod ▸ Nat.prime_of_mem_primeFactors hp_mem)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H1_R1.H2 := by
  intro hH1 hH2 hH3 k j B
  let M := max 7 (max B (2 ^ (2 ^ k : ℕ) + 2))
  have hfin3 := hH3 k j B
  have hfin_prime : {p : ℕ | p.Prime ∧ Odd p ∧ 7 ≤ p ∧ ¬ p ∣ 2 ^ (2 ^ k : ℕ) + 1 ∧
      let x := (2 ^ ((2 ^ k) * p) + 1) / (2 ^ (2 ^ k : ℕ) + 1)
      Nat.Prime x ∧ 2 * p ∣ x - 1 ∧
      ∃ m : ℕ, Odd m ∧ Nat.Coprime x m ∧
        (∀ r ∈ m.primeFactors, m.factorization r ≤ 1 + B.factorization r) ∧
        (1 + x) * (∏ q ∈ m.primeFactors, (1 + q) ^ m.factorization q) =
          2 ^ (j + (2 ^ k) * p - (2 ^ k + 1)) * m}.Finite := by
    by_cases hk0 : k = 0
    · subst hk0
      refine (hH1 j B).subset ?_
      intro p hp
      rcases hp with ⟨hp_prime, hp_odd, hp7, _, hx_prime, _, m, hm_odd, hcop, hm_fac, heq⟩
      have h1_eq : (2 ^ 0 : ℕ) = 1 := by decide
      simp only [h1_eq, one_mul] at hx_prime hcop heq
      have h4eq : 1 + (2 ^ p + 1) / 3 = 4 * ((2 ^ (p - 2) + 1) / 3) :=
        wagstaff_succ_eq hp_odd (by omega)
      have hpow_split : 2 ^ (j + p - 2) = 4 * 2 ^ (j + p - 4) := by
        conv_lhs => rw [show j + p - 2 = 2 + (j + p - 4) by omega, pow_add]
        norm_num
      have heq' : ((2 ^ (p - 2) + 1) / 3) *
          (∏ q ∈ m.primeFactors, (1 + q) ^ m.factorization q) = 2 ^ (j + p - 4) * m := by
        apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
        rw [← mul_assoc, ← h4eq, ← mul_assoc, ← hpow_split]
        exact heq
      have hodd_w : Odd ((2 ^ (p - 2) + 1) / 3) := by
        have hp2_odd : Odd (p - 2) := by obtain ⟨t, rfl⟩ := hp_odd; exact ⟨t - 1, by omega⟩
        simpa using quot_odd (k := 0) hp2_odd
      have hdvd_m : (2 ^ (p - 2) + 1) / 3 ∣ m := by
        have hdvd_rhs : (2 ^ (p - 2) + 1) / 3 ∣ 2 ^ (j + p - 4) * m := ⟨_, heq'.symm⟩
        have hcop2 : Nat.Coprime ((2 ^ (p - 2) + 1) / 3) (2 ^ (j + p - 4)) :=
          (Nat.prime_two.coprime_iff_not_dvd.mpr hodd_w.not_two_dvd_nat).symm.pow_right _
        exact hcop2.dvd_of_dvd_mul_left hdvd_rhs
      exact ⟨hp_prime, hp_odd, hp7, hx_prime, m, hm_odd, hcop, hdvd_m, hm_fac, heq'⟩
    · by_cases hk1 : k = 1
      · subst hk1
        refine Set.finite_empty.subset ?_
        intro p hp
        rcases hp with ⟨_, hp_odd, hp7, _, hx_prime, _⟩
        have h2 : (2 ^ 1 : ℕ) = 2 := by decide
        simp only [h2] at hx_prime
        exact absurd hx_prime (sophie_germain_not_prime hp_odd (by omega))
      · exact hH2 k j B (by omega)
  refine ((hfin_prime.union hfin3).union (Set.finite_lt_nat M)).subset ?_
  intro p hp
  by_cases hpm : p < M
  · exact Or.inr hpm
  · left
    have hp7 : 7 ≤ p := le_trans (le_max_left 7 _) (not_lt.mp hpm)
    have hpB : B ≤ p := le_trans (le_trans (le_max_left B _) (le_max_right 7 _)) (not_lt.mp hpm)
    have hpBase : 2 ^ (2 ^ k : ℕ) + 2 ≤ p :=
      le_trans (le_trans (le_max_right B _) (le_max_right 7 _)) (not_lt.mp hpm)
    rcases hp with ⟨hp_prime, hp_odd, d, hd_odd, hd_fac, heq⟩
    have hp_ndvd : ¬ p ∣ 2 ^ (2 ^ k : ℕ) + 1 :=
      Nat.not_dvd_of_pos_of_lt (by positivity) (by omega)
    set x := (2 ^ ((2 ^ k) * p) + 1) / (2 ^ (2 ^ k : ℕ) + 1)
    have hbase_dvd : 2 ^ (2 ^ k : ℕ) + 1 ∣ 2 ^ ((2 ^ k) * p) + 1 := by
      rw [pow_mul]
      exact base_dvd_pow_add_one hp_odd
    have hmul_x : (2 ^ (2 ^ k : ℕ) + 1) * x = 2 ^ ((2 ^ k) * p) + 1 :=
      Nat.mul_div_cancel' hbase_dvd
    have hx_odd : Odd x := quot_odd hp_odd
    have hx_gt1 : 1 < x := quot_gt_one hp_odd (by omega)
    have hx_ne0 : x ≠ 0 := by omega
    have hd_ne0 : d ≠ 0 := by obtain ⟨t, rfl⟩ := hd_odd; omega
    have hexp_le : 2 ^ k + 1 ≤ j + (2 ^ k) * p := by
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      nlinarith
    have hred1 : x * (∏ q ∈ d.primeFactors, (1 + q) ^ d.factorization q) =
        2 ^ (j + (2 ^ k) * p - (2 ^ k + 1)) * d := by
      have hpow_eq : 2 ^ j * 2 ^ ((2 ^ k) * p) =
          2 ^ (2 ^ k + 1 : ℕ) * 2 ^ (j + (2 ^ k) * p - (2 ^ k + 1)) := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 ^ (2 ^ k + 1 : ℕ) * (2 ^ (2 ^ k : ℕ) + 1) by positivity)
      calc
        2 ^ (2 ^ k + 1 : ℕ) * (2 ^ (2 ^ k : ℕ) + 1) *
            (x * ∏ q ∈ d.primeFactors, (1 + q) ^ d.factorization q)
            = 2 ^ (2 ^ k + 1 : ℕ) * ((2 ^ (2 ^ k : ℕ) + 1) * x) *
                (∏ q ∈ d.primeFactors, (1 + q) ^ d.factorization q) := by ring
        _ = 2 ^ (2 ^ k + 1 : ℕ) * (2 ^ ((2 ^ k) * p) + 1) *
                (∏ q ∈ d.primeFactors, (1 + q) ^ d.factorization q) := by rw [hmul_x]
        _ = (2 ^ (2 ^ k : ℕ) + 1) * (2 ^ j * 2 ^ ((2 ^ k) * p)) * d := heq
        _ = 2 ^ (2 ^ k + 1 : ℕ) * (2 ^ (2 ^ k : ℕ) + 1) *
                (2 ^ (j + (2 ^ k) * p - (2 ^ k + 1)) * d) := by rw [hpow_eq]; ring
    have hcop_x2 : Nat.Coprime x (2 ^ (j + (2 ^ k) * p - (2 ^ k + 1))) :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr hx_odd.not_two_dvd_nat).symm.pow_right _
    have hx_dvd_d : x ∣ d := hcop_x2.dvd_of_dvd_mul_left ⟨_, hred1.symm⟩
    set m := d / x
    have hdxm : x * m = d := Nat.mul_div_cancel' hx_dvd_d
    have hm_odd : Odd m := (Nat.odd_mul.mp (hdxm ▸ hd_odd)).2
    have hm_ne0 : m ≠ 0 := by obtain ⟨t, ht⟩ := hm_odd; omega
    have hq_mod : ∀ q ∈ x.primeFactors, 2 * p ∣ q - 1 :=
      fun q hq => prime_factor_dvd_sub_one hp_prime hp_odd hp_ndvd hq
    have hBfac_zero : ∀ q ∈ x.primeFactors, B.factorization q = 0 := by
      intro q hq
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hdvd := hq_mod q hq
      have hqgt : 1 < q := hqp.one_lt
      have hle : 2 * p ≤ q - 1 := Nat.le_of_dvd (by omega) hdvd
      by_cases hB0 : B = 0
      · simp [hB0]
      · exact Nat.factorization_eq_zero_of_not_dvd
          (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hB0) (by omega))
    have hx_sq : Squarefree x := by
      rw [Nat.squarefree_iff_factorization_le_one hx_ne0]
      intro q
      by_cases hq : q ∈ x.primeFactors
      · have hqd : q ∈ d.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
            (Nat.dvd_of_mem_primeFactors hq).trans hx_dvd_d, hd_ne0⟩
        have hle1 : x.factorization q ≤ d.factorization q :=
          (Nat.factorization_le_iff_dvd hx_ne0 hd_ne0).mpr hx_dvd_d q
        have hle2 := hd_fac q hqd
        rw [hBfac_zero q hq, add_zero] at hle2
        omega
      · by_cases hqp : q.Prime
        · have hnd : ¬ q ∣ x := fun hd => hq (Nat.mem_primeFactors.mpr ⟨hqp, hd, hx_ne0⟩)
          rw [Nat.factorization_eq_zero_of_not_dvd hnd]
          exact Nat.zero_le 1
        · rw [Nat.factorization_eq_zero_of_not_prime x hqp]
          exact Nat.zero_le 1
    have hcop_xm : Nat.Coprime x m := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hg
      let q := (Nat.gcd x m).minFac
      have hqp : q.Prime := Nat.minFac_prime hg
      have hqx : q ∣ x := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left x m)
      have hqm : q ∣ m := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right x m)
      have hq_mem : q ∈ x.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqx, hx_ne0⟩
      have hqd_mem : q ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqx.trans hx_dvd_d, hd_ne0⟩
      have hfac_d : d.factorization q = x.factorization q + m.factorization q := by
        rw [← hdxm, Nat.factorization_mul hx_ne0 hm_ne0, Finsupp.add_apply]
      have hx1 : 1 ≤ x.factorization q := Nat.Prime.factorization_pos_of_dvd hqp hx_ne0 hqx
      have hm1 : 1 ≤ m.factorization q := Nat.Prime.factorization_pos_of_dvd hqp hm_ne0 hqm
      have hbd := hd_fac q hqd_mem
      rw [hBfac_zero q hq_mem, add_zero] at hbd
      omega
    have hm_fac : ∀ r ∈ m.primeFactors, m.factorization r ≤ 1 + B.factorization r := by
      intro r hr
      have hrp := Nat.prime_of_mem_primeFactors hr
      have hrd : r ∈ d.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hrp, (Nat.dvd_of_mem_primeFactors hr).trans ⟨x, by rw [mul_comm, hdxm]⟩, hd_ne0⟩
      have hle : m.factorization r ≤ d.factorization r :=
        (Nat.factorization_le_iff_dvd hm_ne0 hd_ne0).mpr ⟨x, by rw [mul_comm, hdxm]⟩ r
      exact le_trans hle (hd_fac r hrd)
    have hprod_x_eq : (∏ q ∈ x.primeFactors, (1 + q) ^ x.factorization q) =
        ∏ q ∈ x.primeFactors, (1 + q) := by
      refine Finset.prod_congr rfl fun q hq => ?_
      have hle := (Nat.squarefree_iff_factorization_le_one hx_ne0).mp hx_sq q
      have hge := Nat.Prime.factorization_pos_of_dvd
        (Nat.prime_of_mem_primeFactors hq) hx_ne0 (Nat.dvd_of_mem_primeFactors hq)
      rw [show x.factorization q = 1 by omega, pow_one]
    have hcancel : (∏ q ∈ x.primeFactors, (1 + q)) *
        (∏ q ∈ m.primeFactors, (1 + q) ^ m.factorization q) =
        2 ^ (j + (2 ^ k) * p - (2 ^ k + 1)) * m := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hx_ne0)
      calc
        x * ((∏ q ∈ x.primeFactors, (1 + q)) *
            (∏ q ∈ m.primeFactors, (1 + q) ^ m.factorization q))
            = x * ((∏ q ∈ x.primeFactors, (1 + q) ^ x.factorization q) *
                (∏ q ∈ m.primeFactors, (1 + q) ^ m.factorization q)) := by rw [hprod_x_eq]
        _ = x * (∏ q ∈ d.primeFactors, (1 + q) ^ d.factorization q) := by
              rw [← hdxm, prod_succ_mul_of_coprime hx_ne0 hm_ne0 hcop_xm]
        _ = 2 ^ (j + (2 ^ k) * p - (2 ^ k + 1)) * d := hred1
        _ = x * (2 ^ (j + (2 ^ k) * p - (2 ^ k + 1)) * m) := by rw [← hdxm]; ring
    by_cases hxp : Nat.Prime x
    · left
      have h1x : ∏ q ∈ x.primeFactors, (1 + q) = 1 + x := by
        rw [Nat.Prime.primeFactors hxp, Finset.prod_singleton]
      rw [h1x] at hcancel
      have hx_mem : x ∈ x.primeFactors := by rw [Nat.Prime.primeFactors hxp]; exact Finset.mem_singleton_self x
      exact ⟨hp_prime, hp_odd, hp7, hp_ndvd, hxp, hq_mod x hx_mem, m, hm_odd, hcop_xm, hm_fac, hcancel⟩
    · right
      have hcard2 : 2 ≤ x.primeFactors.card :=
        two_le_card_of_squarefree_not_prime hx_sq hxp (by omega)
      have hshift : ∀ r, Nat.Prime r → r ≠ 2 →
          (∑ q ∈ x.primeFactors, (1 + q).factorization r) ≤ m.factorization r := by
        intro r hrp hr2
        have hdvd_rhs : (∏ q ∈ x.primeFactors, (1 + q)) ∣ 2 ^ (j + (2 ^ k) * p - (2 ^ k + 1)) * m :=
          ⟨_, hcancel.symm⟩
        have hnz : ∏ q ∈ x.primeFactors, (1 + q) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun q _ => by omega
        have hle_rhs : (∏ q ∈ x.primeFactors, (1 + q)).factorization r ≤
            (2 ^ (j + (2 ^ k) * p - (2 ^ k + 1)) * m).factorization r :=
          (Nat.factorization_le_iff_dvd hnz (mul_ne_zero (by positivity) hm_ne0)).mpr hdvd_rhs r
        rw [Nat.factorization_prod (fun q _ => by omega), Finsupp.finsetSum_apply] at hle_rhs
        rw [Nat.factorization_mul (by positivity) hm_ne0, Finsupp.add_apply,
          Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hle_rhs
        have h2r : (2 : ℕ).factorization r = 0 :=
          Nat.factorization_eq_zero_of_not_dvd fun hd =>
            hr2 ((Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).mp hd)
        rw [h2r, mul_zero, zero_add] at hle_rhs
        exact hle_rhs
      exact ⟨hp_prime, hp_odd, hp7, hp_ndvd, hx_sq, hcard2, hq_mod, m, hm_odd, hcop_xm,
        hm_fac, hshift, hcancel⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H1_R1_H2_R1
