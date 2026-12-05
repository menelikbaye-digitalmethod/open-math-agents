import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1

/-!
Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H1.R1.H1:
hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H1.R1.
Credit: @pankovpv
-/

namespace OMA.OddWeirdSixH1

open Finset

/- ### Section 1: Power sums, divisor sums, and 6-prime support classification -/

private def powerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powerSum p e + p ^ (e + 1)

private lemma powerSum_succ_eq (p e : ℕ) : powerSum p (e + 1) = 1 + p * powerSum p e := by
  induction e with
  | zero => simp [powerSum]
  | succ k ih =>
    calc powerSum p (k + 2)
        = powerSum p (k + 1) + p ^ (k + 2) := rfl
      _ = (1 + p * powerSum p k) + p * p ^ (k + 1) := by rw [ih, pow_succ']
      _ = 1 + p * (powerSum p k + p ^ (k + 1)) := by ring
      _ = 1 + p * powerSum p (k + 1) := rfl

private lemma powerSum_eq_sum (p e : ℕ) : powerSum p e = ∑ i ∈ range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powerSum]
  | succ k ih => simp [powerSum, sum_range_succ, ih]

private lemma powerSum_eq_sigma {p : ℕ} (hp : p.Prime) (e : ℕ) :
    powerSum p e = ∑ d ∈ (p ^ e).divisors, d := by
  rw [powerSum_eq_sum, Nat.sum_divisors_prime_pow hp]

private lemma powerSum_pos (p e : ℕ) : 0 < powerSum p e := by
  induction e with
  | zero => simp [powerSum]
  | succ k ih => simp only [powerSum]; omega

private lemma powerSum_mul_sub_lt {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    powerSum p e * (p - 1) < p ^ (e + 1) := by
  induction e with
  | zero => simp [powerSum]; omega
  | succ k ih =>
    have h1 : powerSum p (k + 1) = powerSum p k + p ^ (k + 1) := rfl
    rw [h1, add_mul]
    conv_rhs => rw [pow_succ]
    have h2 : p ^ (k + 1) * (p - 1) + p ^ (k + 1) = p ^ (k + 1) * p := by
      have : p - 1 + 1 = p := by omega
      calc p ^ (k + 1) * (p - 1) + p ^ (k + 1) = p ^ (k + 1) * (p - 1 + 1) := by ring
        _ = p ^ (k + 1) * p := by rw [this]
    omega

private lemma powerSum_le_ceil_mul {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    powerSum p e * (p - 1) ≤ p * p ^ e := by
  have h := powerSum_mul_sub_lt hp e
  rw [pow_succ'] at h
  omega

private lemma powerSum_step_le_ceil {p b e : ℕ} (hb : 2 ≤ b) (hbp : b ≤ p) :
    powerSum p e * (b - 1) ≤ b * p ^ e := by
  have hp2 : 2 ≤ p := le_trans hb hbp
  have h1 : powerSum p e * (p - 1) ≤ p * p ^ e := powerSum_le_ceil_mul hp2 e
  have h2 : (b - 1) * p ≤ b * (p - 1) := by
    have hb1 : (b - 1) + 1 = b := by omega
    have hp1 : (p - 1) + 1 = p := by omega
    have heq : (b - 1) * p + p = b * (p - 1) + b := by
      calc (b - 1) * p + p = ((b - 1) + 1) * p := by ring
        _ = b * p := by rw [hb1]
        _ = b * ((p - 1) + 1) := by rw [hp1]
        _ = b * (p - 1) + b := by ring
    omega
  have h3 : powerSum p e * (b - 1) * (p - 1) ≤ b * p ^ e * (p - 1) := by
    calc powerSum p e * (b - 1) * (p - 1)
        = powerSum p e * (p - 1) * (b - 1) := by ring
      _ ≤ (p * p ^ e) * (b - 1) := Nat.mul_le_mul_right _ h1
      _ = ((b - 1) * p) * p ^ e := by ring
      _ ≤ (b * (p - 1)) * p ^ e := Nat.mul_le_mul_right _ h2
      _ = b * p ^ e * (p - 1) := by ring
  exact Nat.le_of_mul_le_mul_right h3 (by omega : 0 < p - 1)

private lemma powerSum_ratio_mono {p a b : ℕ} (hp : 2 ≤ p) (hab : a ≤ b) :
    powerSum p a * p ^ b ≤ powerSum p b * p ^ a := by
  induction hab with
  | refl => exact le_rfl
  | @step k _ ih =>
    have hsucc : powerSum p (k + 1) = 1 + p * powerSum p k := powerSum_succ_eq p k
    rw [hsucc, pow_succ']
    calc powerSum p a * (p * p ^ k) = p * (powerSum p a * p ^ k) := by ring
      _ ≤ p * (powerSum p k * p ^ a) := Nat.mul_le_mul_left p ih
      _ ≤ (1 + p * powerSum p k) * p ^ a := by
        have : p * (powerSum p k * p ^ a) = (p * powerSum p k) * p ^ a := by ring
        rw [this, add_mul, one_mul]; omega

private lemma deficient_sum_divisors {n : ℕ} (h : n.Deficient) : ∑ d ∈ n.divisors, d < 2 * n := by
  have h1 : ∑ d ∈ n.properDivisors, d < n := h
  have h2 := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  omega

private lemma sigma_eq_prod_four {c p1 p2 p3 p4 e1 e2 e3 e4 : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (hc : c = p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) :
    ∑ d ∈ c.divisors, d =
      powerSum p1 e1 * powerSum p2 e2 * powerSum p3 e3 * powerSum p4 e4 := by
  have hcop : ∀ a b : ℕ, a.Prime → b.Prime → a < b → a.Coprime b := fun a b ha hb hlt =>
    (ha.coprime_iff_not_dvd).mpr (fun hd => by have := (Nat.prime_dvd_prime_iff_eq ha hb).mp hd; omega)
  have hc12 : (p1 ^ e1).Coprime (p2 ^ e2) := (hcop _ _ hp1 hp2 h12).pow _ _
  have hc12_3 : (p1 ^ e1 * p2 ^ e2).Coprime (p3 ^ e3) :=
    ((hcop _ _ hp1 hp3 (by omega)).pow _ _).mul_left ((hcop _ _ hp2 hp3 h23).pow _ _)
  have hc123_4 : (p1 ^ e1 * p2 ^ e2 * p3 ^ e3).Coprime (p4 ^ e4) :=
    (((hcop _ _ hp1 hp4 (by omega)).pow _ _).mul_left ((hcop _ _ hp2 hp4 (by omega)).pow _ _)).mul_left
      ((hcop _ _ hp3 hp4 h34).pow _ _)
  rw [hc, hc123_4.sum_divisors_mul, hc12_3.sum_divisors_mul, hc12.sum_divisors_mul,
    ← powerSum_eq_sigma hp1, ← powerSum_eq_sigma hp2, ← powerSum_eq_sigma hp3,
    ← powerSum_eq_sigma hp4]

private lemma sigma_eq_prod_five {m p1 p2 p3 p4 p5 e1 e2 e3 e4 e5 : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hm : m = p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) :
    ∑ d ∈ m.divisors, d =
      powerSum p1 e1 * powerSum p2 e2 * powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5 := by
  have hcop : ∀ a b : ℕ, a.Prime → b.Prime → a < b → a.Coprime b := fun a b ha hb hlt =>
    (ha.coprime_iff_not_dvd).mpr (fun hd => by have := (Nat.prime_dvd_prime_iff_eq ha hb).mp hd; omega)
  have hc1234_5 : (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4).Coprime (p5 ^ e5) :=
    ((((hcop _ _ hp1 hp5 (by omega)).pow _ _).mul_left ((hcop _ _ hp2 hp5 (by omega)).pow _ _)).mul_left
      ((hcop _ _ hp3 hp5 (by omega)).pow _ _)).mul_left ((hcop _ _ hp4 hp5 h45).pow _ _)
  rw [hm, hc1234_5.sum_divisors_mul,
    sigma_eq_prod_four hp1 hp2 hp3 hp4 h12 h23 h34 rfl, ← powerSum_eq_sigma hp5]

private lemma sigma_eq_prod_six {n p1 p2 p3 p4 p5 p6 e1 e2 e3 e4 e5 e6 : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hn : n = p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) :
    ∑ d ∈ n.divisors, d =
      powerSum p1 e1 * powerSum p2 e2 * powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5 * powerSum p6 e6 := by
  have hcop : ∀ a b : ℕ, a.Prime → b.Prime → a < b → a.Coprime b := fun a b ha hb hlt =>
    (ha.coprime_iff_not_dvd).mpr (fun hd => by have := (Nat.prime_dvd_prime_iff_eq ha hb).mp hd; omega)
  have hc12345_6 : (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5).Coprime (p6 ^ e6) :=
    (((((hcop _ _ hp1 hp6 (by omega)).pow _ _).mul_left ((hcop _ _ hp2 hp6 (by omega)).pow _ _)).mul_left
      ((hcop _ _ hp3 hp6 (by omega)).pow _ _)).mul_left ((hcop _ _ hp4 hp6 (by omega)).pow _ _)).mul_left
      ((hcop _ _ hp5 hp6 h56).pow _ _)
  rw [hn, hc12345_6.sum_divisors_mul,
    sigma_eq_prod_five hp1 hp2 hp3 hp4 hp5 h12 h23 h34 h45 rfl, ← powerSum_eq_sigma hp6]

private lemma ceil_bound_six_e1 {n p3 p4 p5 p6 e2 e3 e4 e5 e6 b2 b3 b4 b5 b6 : ℕ}
    (ha : n.Abundant)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h53 : 5 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hn : n = 3 ^ 1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6)
    (hb2 : 2 ≤ b2) (h2 : b2 ≤ 5)
    (hb3 : 2 ≤ b3) (h3 : b3 ≤ p3)
    (hb4 : 2 ≤ b4) (h4 : b4 ≤ p4)
    (hb5 : 2 ≤ b5) (h5 : b5 ≤ p5)
    (hb6 : 2 ≤ b6) (h6 : b6 ≤ p6) :
    2 * 3 * (b2 - 1) * (b3 - 1) * (b4 - 1) * (b5 - 1) * (b6 - 1) <
      4 * b2 * b3 * b4 * b5 * b6 := by
  have hgt : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
  rw [sigma_eq_prod_six (by decide) (by decide) hp3 hp4 hp5 hp6 (by decide) h53 h34 h45 h56 hn] at hgt
  have hs1 : powerSum 3 1 = 4 := by decide
  rw [hs1] at hgt
  have hDpos : 0 < (b2 - 1) * (b3 - 1) * (b4 - 1) * (b5 - 1) * (b6 - 1) := by
    apply Nat.mul_pos; apply Nat.mul_pos; apply Nat.mul_pos; apply Nat.mul_pos
    all_goals omega
  have hmul : 2 * n * ((b2 - 1) * (b3 - 1) * (b4 - 1) * (b5 - 1) * (b6 - 1)) <
      (4 * powerSum 5 e2 * powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5 * powerSum p6 e6) *
        ((b2 - 1) * (b3 - 1) * (b4 - 1) * (b5 - 1) * (b6 - 1)) :=
    Nat.mul_lt_mul_of_pos_right hgt hDpos
  have hc2 := powerSum_step_le_ceil hb2 h2 (e := e2)
  have hc3 := powerSum_step_le_ceil hb3 h3 (e := e3)
  have hc4 := powerSum_step_le_ceil hb4 h4 (e := e4)
  have hc5 := powerSum_step_le_ceil hb5 h5 (e := e5)
  have hc6 := powerSum_step_le_ceil hb6 h6 (e := e6)
  have hprod :
      (4 * powerSum 5 e2 * powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5 * powerSum p6 e6) *
        ((b2 - 1) * (b3 - 1) * (b4 - 1) * (b5 - 1) * (b6 - 1)) ≤
      (4 * b2 * b3 * b4 * b5 * b6) * (5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) := by
    have hL : (4 * powerSum 5 e2 * powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5 * powerSum p6 e6) *
        ((b2 - 1) * (b3 - 1) * (b4 - 1) * (b5 - 1) * (b6 - 1)) =
        4 * (powerSum 5 e2 * (b2 - 1)) * (powerSum p3 e3 * (b3 - 1)) * (powerSum p4 e4 * (b4 - 1)) *
          (powerSum p5 e5 * (b5 - 1)) * (powerSum p6 e6 * (b6 - 1)) := by ring
    have hR : (4 * b2 * b3 * b4 * b5 * b6) * (5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) =
        4 * (b2 * 5 ^ e2) * (b3 * p3 ^ e3) * (b4 * p4 ^ e4) * (b5 * p5 ^ e5) * (b6 * p6 ^ e6) := by ring
    rw [hL, hR]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 4 hc2) hc3) hc4) hc5) hc6
  have hlt : 2 * n * ((b2 - 1) * (b3 - 1) * (b4 - 1) * (b5 - 1) * (b6 - 1)) <
      (4 * b2 * b3 * b4 * b5 * b6) * (5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) :=
    lt_of_lt_of_le hmul hprod
  have hL2 : 2 * n * ((b2 - 1) * (b3 - 1) * (b4 - 1) * (b5 - 1) * (b6 - 1)) =
      (2 * 3 * (b2 - 1) * (b3 - 1) * (b4 - 1) * (b5 - 1) * (b6 - 1)) *
        (5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) := by
    conv_lhs => rw [hn]
    ring
  rw [hL2] at hlt
  exact Nat.lt_of_mul_lt_mul_right hlt

private lemma ceil_bound_six_e1_e2 {n p3 p4 p5 p6 e3 e4 e5 e6 b3 b4 b5 b6 : ℕ}
    (ha : n.Abundant)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h53 : 5 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hn : n = 3 ^ 1 * 5 ^ 1 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6)
    (hb3 : 2 ≤ b3) (h3 : b3 ≤ p3)
    (hb4 : 2 ≤ b4) (h4 : b4 ≤ p4)
    (hb5 : 2 ≤ b5) (h5 : b5 ≤ p5)
    (hb6 : 2 ≤ b6) (h6 : b6 ≤ p6) :
    2 * 15 * (b3 - 1) * (b4 - 1) * (b5 - 1) * (b6 - 1) <
      24 * b3 * b4 * b5 * b6 := by
  have hgt : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
  rw [sigma_eq_prod_six (by decide) (by decide) hp3 hp4 hp5 hp6 (by decide) h53 h34 h45 h56 hn] at hgt
  have hs1 : powerSum 3 1 = 4 := by decide
  have hs2 : powerSum 5 1 = 6 := by decide
  rw [hs1, hs2] at hgt
  have hDpos : 0 < (b3 - 1) * (b4 - 1) * (b5 - 1) * (b6 - 1) := by
    apply Nat.mul_pos; apply Nat.mul_pos; apply Nat.mul_pos
    all_goals omega
  have hmul : 2 * n * ((b3 - 1) * (b4 - 1) * (b5 - 1) * (b6 - 1)) <
      (4 * 6 * powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5 * powerSum p6 e6) *
        ((b3 - 1) * (b4 - 1) * (b5 - 1) * (b6 - 1)) :=
    Nat.mul_lt_mul_of_pos_right hgt hDpos
  have hc3 := powerSum_step_le_ceil hb3 h3 (e := e3)
  have hc4 := powerSum_step_le_ceil hb4 h4 (e := e4)
  have hc5 := powerSum_step_le_ceil hb5 h5 (e := e5)
  have hc6 := powerSum_step_le_ceil hb6 h6 (e := e6)
  have hprod :
      (4 * 6 * powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5 * powerSum p6 e6) *
        ((b3 - 1) * (b4 - 1) * (b5 - 1) * (b6 - 1)) ≤
      (24 * b3 * b4 * b5 * b6) * (p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) := by
    have hL : (4 * 6 * powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5 * powerSum p6 e6) *
        ((b3 - 1) * (b4 - 1) * (b5 - 1) * (b6 - 1)) =
        24 * (powerSum p3 e3 * (b3 - 1)) * (powerSum p4 e4 * (b4 - 1)) *
          (powerSum p5 e5 * (b5 - 1)) * (powerSum p6 e6 * (b6 - 1)) := by ring
    have hR : (24 * b3 * b4 * b5 * b6) * (p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) =
        24 * (b3 * p3 ^ e3) * (b4 * p4 ^ e4) * (b5 * p5 ^ e5) * (b6 * p6 ^ e6) := by ring
    rw [hL, hR]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 24 hc3) hc4) hc5) hc6
  have hlt := lt_of_lt_of_le hmul hprod
  have hL2 : 2 * n * ((b3 - 1) * (b4 - 1) * (b5 - 1) * (b6 - 1)) =
      (2 * 15 * (b3 - 1) * (b4 - 1) * (b5 - 1) * (b6 - 1)) *
        (p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) := by
    conv_lhs => rw [hn]
    ring
  rw [hL2] at hlt
  exact Nat.lt_of_mul_lt_mul_right hlt

private lemma ceil_bound_six_e1_e2_e3 {n p4 p5 p6 e4 e5 e6 b4 b5 b6 : ℕ}
    (ha : n.Abundant)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h74 : 7 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hn : n = 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6)
    (hb4 : 2 ≤ b4) (h4 : b4 ≤ p4)
    (hb5 : 2 ≤ b5) (h5 : b5 ≤ p5)
    (hb6 : 2 ≤ b6) (h6 : b6 ≤ p6) :
    2 * 105 * (b4 - 1) * (b5 - 1) * (b6 - 1) <
      192 * b4 * b5 * b6 := by
  have hgt : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
  rw [sigma_eq_prod_six (by decide) (by decide) (by decide) hp4 hp5 hp6
    (by decide) (by decide) h74 h45 h56 hn] at hgt
  have hs1 : powerSum 3 1 = 4 := by decide
  have hs2 : powerSum 5 1 = 6 := by decide
  have hs3 : powerSum 7 1 = 8 := by decide
  rw [hs1, hs2, hs3] at hgt
  have hDpos : 0 < (b4 - 1) * (b5 - 1) * (b6 - 1) := by
    apply Nat.mul_pos; apply Nat.mul_pos
    all_goals omega
  have hmul : 2 * n * ((b4 - 1) * (b5 - 1) * (b6 - 1)) <
      (4 * 6 * 8 * powerSum p4 e4 * powerSum p5 e5 * powerSum p6 e6) *
        ((b4 - 1) * (b5 - 1) * (b6 - 1)) :=
    Nat.mul_lt_mul_of_pos_right hgt hDpos
  have hc4 := powerSum_step_le_ceil hb4 h4 (e := e4)
  have hc5 := powerSum_step_le_ceil hb5 h5 (e := e5)
  have hc6 := powerSum_step_le_ceil hb6 h6 (e := e6)
  have hprod :
      (4 * 6 * 8 * powerSum p4 e4 * powerSum p5 e5 * powerSum p6 e6) *
        ((b4 - 1) * (b5 - 1) * (b6 - 1)) ≤
      (192 * b4 * b5 * b6) * (p4 ^ e4 * p5 ^ e5 * p6 ^ e6) := by
    have hL : (4 * 6 * 8 * powerSum p4 e4 * powerSum p5 e5 * powerSum p6 e6) *
        ((b4 - 1) * (b5 - 1) * (b6 - 1)) =
        192 * (powerSum p4 e4 * (b4 - 1)) * (powerSum p5 e5 * (b5 - 1)) *
          (powerSum p6 e6 * (b6 - 1)) := by ring
    have hR : (192 * b4 * b5 * b6) * (p4 ^ e4 * p5 ^ e5 * p6 ^ e6) =
        192 * (b4 * p4 ^ e4) * (b5 * p5 ^ e5) * (b6 * p6 ^ e6) := by ring
    rw [hL, hR]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 192 hc4) hc5) hc6
  have hlt := lt_of_lt_of_le hmul hprod
  have hL2 : 2 * n * ((b4 - 1) * (b5 - 1) * (b6 - 1)) =
      (2 * 105 * (b4 - 1) * (b5 - 1) * (b6 - 1)) * (p4 ^ e4 * p5 ^ e5 * p6 ^ e6) := by
    conv_lhs => rw [hn]
    ring
  rw [hL2] at hlt
  exact Nat.lt_of_mul_lt_mul_right hlt

private lemma next_prime_ge {p : ℕ} (b c : ℕ) (hp : p.Prime) (hge : b ≤ p)
    (hnone : ∀ q, b ≤ q → q < c → ¬ q.Prime) : c ≤ p := by
  by_contra hlt
  exact hnone p hge (by omega) hp

private lemma extract_six_primes {n : ℕ} (ho : Odd n) (ha : n.Abundant)
    (hcard : n.primeFactors.card = 6) (he3 : n.factorization 3 = 1) (hd5 : 5 ∣ n)
    (hex : ∃ p ∈ ({7, 11, 13, 17, 19} : Finset ℕ), p ∣ n) :
    ∃ p3 p4 p5 p6 e2 e3 e4 e5 e6,
      p3.Prime ∧ p4.Prime ∧ p5.Prime ∧ p6.Prime ∧
      5 < p3 ∧ p3 < p4 ∧ p4 < p5 ∧ p5 < p6 ∧
      1 ≤ e2 ∧ 1 ≤ e3 ∧ 1 ≤ e4 ∧ 1 ≤ e5 ∧ 1 ≤ e6 ∧
      n = 3 ^ 1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 ∧
      (p3 = 7 ∨ p3 = 11 ∨ p3 = 13 ∨ p3 = 17) := by
  have hn0 : n ≠ 0 := by
    intro h0; subst h0; exact absurd ha (by decide)
  set L := n.primeFactors.sort (· ≤ ·) with hLdef
  have hLlen : L.length = 6 := by rw [hLdef, Finset.length_sort]; exact hcard
  have hLsorted : L.Pairwise (· < ·) := by
    have hs := Finset.pairwise_sort n.primeFactors (· ≤ ·)
    have hnd := Finset.sort_nodup n.primeFactors (· ≤ ·)
    exact (List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
      have hle := List.pairwise_iff_getElem.mp hs i j hi hj hij
      have hne : L[i] ≠ L[j] := fun h => by
        have h1 : (⟨i, hi⟩ : Fin L.length) = ⟨j, hj⟩ :=
          (List.nodup_iff_injective_getElem.mp hnd) (by simpa [L] using h)
        simp only [Fin.mk.injEq] at h1; omega
      exact lt_of_le_of_ne hle hne)
  rcases hL_eq : L with _ | ⟨q1, _ | ⟨q2, _ | ⟨q3, _ | ⟨q4, _ | ⟨q5, _ | ⟨q6, _ | _⟩⟩⟩⟩⟩⟩ <;>
    simp [hL_eq] at hLlen
  rw [hL_eq] at hLsorted
  have hlt12 : q1 < q2 := by
    have := List.pairwise_cons.mp hLsorted; exact this.1 q2 (by simp)
  have hlt23 : q2 < q3 := by
    have := List.pairwise_cons.mp (List.pairwise_cons.mp hLsorted).2; exact this.1 q3 (by simp)
  have hlt34 : q3 < q4 := by
    have := List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hLsorted).2).2
    exact this.1 q4 (by simp)
  have hlt45 : q4 < q5 := by
    have := List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp
      (List.pairwise_cons.mp hLsorted).2).2).2
    exact this.1 q5 (by simp)
  have hlt56 : q5 < q6 := by
    have := List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp
      (List.pairwise_cons.mp (List.pairwise_cons.mp hLsorted).2).2).2).2
    exact this.1 q6 (by simp)
  have hmem_pf : ∀ q, q ∈ n.primeFactors ↔ q ∈ [q1, q2, q3, q4, q5, q6] := fun q => by
    rw [← hL_eq, hLdef, Finset.mem_sort]
  have hprime_i : ∀ q ∈ [q1, q2, q3, q4, q5, q6], q.Prime ∧ q ∣ n := fun q hq => by
    have h := Nat.mem_primeFactors.mp ((hmem_pf q).mpr hq)
    exact ⟨h.1, h.2.1⟩
  have ⟨hq1p, hq1d⟩ := hprime_i q1 (by simp)
  have ⟨hq2p, hq2d⟩ := hprime_i q2 (by simp)
  have ⟨hq3p, hq3d⟩ := hprime_i q3 (by simp)
  have ⟨hq4p, hq4d⟩ := hprime_i q4 (by simp)
  have ⟨hq5p, hq5d⟩ := hprime_i q5 (by simp)
  have ⟨hq6p, hq6d⟩ := hprime_i q6 (by simp)
  have hnot2 : ∀ q ∈ [q1, q2, q3, q4, q5, q6], 3 ≤ q := fun q hq => by
    have ⟨hqp, hqd⟩ := hprime_i q hq
    have hq2 : 2 ≤ q := hqp.two_le
    by_contra hlt
    have : q = 2 := by omega
    subst this
    obtain ⟨k, hk⟩ := ho
    obtain ⟨m, hm⟩ := hqd
    omega
  have h3mem : 3 ∈ n.primeFactors := by
    have h3d : 3 ∣ n := (Nat.Prime.dvd_iff_one_le_factorization (by decide) hn0).mpr (by omega)
    exact Nat.mem_primeFactors.mpr ⟨by decide, h3d, hn0⟩
  have h5mem : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, hd5, hn0⟩
  have hq1_ge : 3 ≤ q1 := hnot2 q1 (by simp)
  have h3in := (hmem_pf 3).mp h3mem
  have hq1_eq : q1 = 3 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h3in
    rcases h3in with h | h | h | h | h | h <;> omega
  subst hq1_eq
  have h5in := (hmem_pf 5).mp h5mem
  have hq2_eq : q2 = 5 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h5in
    have hq2_ge : 4 ≤ q2 := by omega
    have hq2_ne4 : q2 ≠ 4 := fun h4 => absurd (h4 ▸ hq2p) (by decide)
    rcases h5in with h | h | h | h | h | h <;> omega
  subst hq2_eq
  -- Show q3 <= 19 from hex
  obtain ⟨r, hr_set, hrd⟩ := hex
  have hrp : r.Prime := by
    simp only [mem_insert, mem_singleton] at hr_set
    rcases hr_set with rfl | rfl | rfl | rfl | rfl <;> decide
  have hr19 : r ≤ 19 := by
    simp only [mem_insert, mem_singleton] at hr_set
    rcases hr_set with rfl | rfl | rfl | rfl | rfl <;> omega
  have hr7 : 7 ≤ r := by
    simp only [mem_insert, mem_singleton] at hr_set
    rcases hr_set with rfl | rfl | rfl | rfl | rfl <;> omega
  have hrin := (hmem_pf r).mp (Nat.mem_primeFactors.mpr ⟨hrp, hrd, hn0⟩)
  have hq3_le19 : q3 ≤ 19 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrin
    rcases hrin with h | h | h | h | h | h <;> omega
  -- Factor n as product of prime powers
  have hpf_eq : n.primeFactors = ({3, 5, q3, q4, q5, q6} : Finset ℕ) := by
    ext q; rw [hmem_pf]; simp
  have hneq : n = 3 ^ 1 * 5 ^ n.factorization 5 * q3 ^ n.factorization q3 *
      q4 ^ n.factorization q4 * q5 ^ n.factorization q5 * q6 ^ n.factorization q6 := by
    have hprod := Nat.prod_primeFactors_pow_factorization hn0
    rw [hpf_eq] at hprod
    rw [Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
      Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
      Finset.prod_insert (by simp; omega), Finset.prod_singleton] at hprod
    rw [he3] at hprod
    linarith [hprod]
  have he2 : 1 ≤ n.factorization 5 :=
    (Nat.Prime.dvd_iff_one_le_factorization (by decide) hn0).mp hq2d
  have he3' : 1 ≤ n.factorization q3 :=
    (Nat.Prime.dvd_iff_one_le_factorization hq3p hn0).mp hq3d
  have he4 : 1 ≤ n.factorization q4 :=
    (Nat.Prime.dvd_iff_one_le_factorization hq4p hn0).mp hq4d
  have he5 : 1 ≤ n.factorization q5 :=
    (Nat.Prime.dvd_iff_one_le_factorization hq5p hn0).mp hq5d
  have he6 : 1 ≤ n.factorization q6 :=
    (Nat.Prime.dvd_iff_one_le_factorization hq6p hn0).mp hq6d
  have hq3_ne19 : q3 ≠ 19 := by
    intro h19
    subst h19
    have hq4_23 : 23 ≤ q4 := next_prime_ge 20 23 hq4p (by omega) (by decide)
    have hq5_29 : 29 ≤ q5 := next_prime_ge 24 29 hq5p (by omega) (by decide)
    have hq6_31 : 31 ≤ q6 := next_prime_ge 30 31 hq6p (by omega) (by decide)
    have hbd := ceil_bound_six_e1 ha hq3p hq4p hq5p hq6p hlt23 hlt34 hlt45 hlt56 hneq
      (by decide) (le_refl 5) (by decide) (le_refl 19) (by decide) hq4_23 (by decide) hq5_29 (by decide) hq6_31
    omega
  have hq3_cases : q3 = 7 ∨ q3 = 11 ∨ q3 = 13 ∨ q3 = 17 := by
    have hlt19 : q3 < 19 := by omega
    interval_cases q3
    all_goals first | (left; rfl) | (right; left; rfl) | (right; right; left; rfl) | (right; right; right; rfl) | (exfalso; exact absurd hq3p (by decide))
  exact ⟨q3, q4, q5, q6, n.factorization 5, n.factorization q3, n.factorization q4,
    n.factorization q5, n.factorization q6, hq3p, hq4p, hq5p, hq6p,
    hlt23, hlt34, hlt45, hlt56, he2, he3', he4, he5, he6, hneq, hq3_cases⟩

/- ### Section 2: Subset sums, divisor density, and base verification -/

private def IsSubsetSum (S : Finset ℕ) (k : ℕ) : Prop :=
  ∃ T ⊆ S, ∑ d ∈ T, d = k

private lemma isSubsetSum_mono {S₁ S₂ : Finset ℕ} (h : S₁ ⊆ S₂) {k : ℕ}
    (hk : IsSubsetSum S₁ k) : IsSubsetSum S₂ k := by
  obtain ⟨T, hT, hsum⟩ := hk
  exact ⟨T, hT.trans h, hsum⟩

private lemma isSubsetSum_compl {S : Finset ℕ} {k : ℕ} (hk : IsSubsetSum S k) :
    IsSubsetSum S ((∑ d ∈ S, d) - k) := by
  obtain ⟨T, hT, hsum⟩ := hk
  refine ⟨S \ T, sdiff_subset, ?_⟩
  have h := Finset.sum_sdiff hT (f := fun d : ℕ => d)
  omega

private lemma isSubsetSum_insert_extend {S : Finset ℕ} {A B x : ℕ}
    (hx : x ∉ S)
    (hcov : ∀ k, A ≤ k → k ≤ B → IsSubsetSum S k)
    (hxle : x ≤ B - A + 1) (hAB : A ≤ B) :
    ∀ k, A ≤ k → k ≤ B + x → IsSubsetSum (insert x S) k := by
  intro k hkA hkB
  by_cases h1 : k ≤ B
  · exact isSubsetSum_mono (subset_insert x S) (hcov k hkA h1)
  · have h2 : A ≤ k - x := by omega
    have h3 : k - x ≤ B := by omega
    obtain ⟨T, hT, hsum⟩ := hcov (k - x) h2 h3
    refine ⟨insert x T, insert_subset_insert x hT, ?_⟩
    rw [sum_insert (fun h => hx (hT h)), hsum]
    omega

private def canSumList : List ℕ → ℕ → Bool
  | _, 0 => true
  | [], _ + 1 => false
  | d :: ds, k =>
    if d ≤ k then canSumList ds (k - d) || canSumList ds k
    else canSumList ds k

private lemma canSumList_sound {ds : List ℕ} (hnd : ds.Nodup) {k : ℕ}
    (h : canSumList ds k = true) : IsSubsetSum ds.toFinset k := by
  induction ds generalizing k with
  | nil =>
    cases k with
    | zero => exact ⟨∅, empty_subset _, by simp⟩
    | succ m => simp [canSumList] at h
  | cons d ds ih =>
    rw [List.nodup_cons] at hnd
    cases k with
    | zero => exact ⟨∅, empty_subset _, by simp⟩
    | succ m =>
      simp only [canSumList] at h
      by_cases hdle : d ≤ m + 1
      · simp only [hdle, ↓reduceIte, Bool.or_eq_true] at h
        rcases h with h1 | h2
        · obtain ⟨T, hT, hsum⟩ := ih hnd.2 h1
          refine ⟨insert d T, ?_, ?_⟩
          · rw [List.toFinset_cons]; exact insert_subset_insert d hT
          · have hdT : d ∉ T := fun hd => hnd.1 (List.mem_toFinset.mp (hT hd))
            rw [sum_insert hdT, hsum]; omega
        · obtain ⟨T, hT, hsum⟩ := ih hnd.2 h2
          exact ⟨T, hT.trans (by rw [List.toFinset_cons]; exact subset_insert d _), hsum⟩
      · simp only [hdle, ↓reduceIte] at h
        obtain ⟨T, hT, hsum⟩ := ih hnd.2 h
        exact ⟨T, hT.trans (by rw [List.toFinset_cons]; exact subset_insert d _), hsum⟩

private def checkTailExtend (A : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | B, d :: ds => decide (d ≤ B - A + 1) && checkTailExtend A (B + d) ds

private lemma checkTailExtend_sound {A B : ℕ} {S : Finset ℕ} {tail : List ℕ}
    (hnd : tail.Nodup) (hdisj : ∀ x ∈ tail, x ∉ S) (hAB : A ≤ B)
    (hcov : ∀ k, A ≤ k → k ≤ B → IsSubsetSum S k)
    (htail : checkTailExtend A B tail = true) :
    ∀ k, A ≤ k → k ≤ B + tail.sum → IsSubsetSum (S ∪ tail.toFinset) k := by
  induction tail generalizing S B with
  | nil =>
    intro k hkA hkB
    simpa using hcov k hkA (by simpa using hkB)
  | cons d ds ih =>
    rw [List.nodup_cons] at hnd
    simp only [checkTailExtend, Bool.and_eq_true, decide_eq_true_eq] at htail
    have hdnot : d ∉ S := hdisj d (by simp)
    have hcov' := isSubsetSum_insert_extend hdnot hcov htail.1 hAB
    have hdisj' : ∀ x ∈ ds, x ∉ insert d S := by
      intro x hx hmem
      simp only [mem_insert] at hmem
      rcases hmem with rfl | hmemS
      · exact hnd.1 hx
      · exact hdisj x (by simp [hx]) hmemS
    have hres := ih hnd.2 hdisj' (by omega : A ≤ B + d) hcov' htail.2
    intro k hkA hkB
    have heq : insert d S ∪ ds.toFinset = S ∪ (d :: ds).toFinset := by
      ext y; simp [or_left_comm, or_comm]
    rw [← heq]
    exact hres k hkA (by simp only [List.sum_cons] at hkB; omega)

private def strictlySorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && strictlySorted (b :: rest)

private lemma strictlySorted_pairwise {xs : List ℕ} (h : strictlySorted xs = true) :
    xs.Pairwise (· < ·) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons a rest ih =>
    cases rest with
    | nil => exact List.pairwise_singleton _ _
    | cons b bs =>
      simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
      have hpw := ih h.2
      refine List.pairwise_cons.mpr ⟨?_, hpw⟩
      intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hybs
      · exact h.1
      · exact lt_trans h.1 ((List.pairwise_cons.mp hpw).1 y hybs)

private lemma strictlySorted_nodup {xs : List ℕ} (h : strictlySorted xs = true) : xs.Nodup :=
  (strictlySorted_pairwise h).imp (fun hlt => ne_of_lt hlt)

private def tightlySorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && decide (b ≤ 3 * a) && tightlySorted (b :: rest)

private lemma tightlySorted_pairwise {xs : List ℕ} (h : tightlySorted xs = true) :
    xs.Pairwise (· < ·) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons a rest ih =>
    cases rest with
    | nil => exact List.pairwise_singleton _ _
    | cons b bs =>
      simp only [tightlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
      have hpw := ih h.2
      refine List.pairwise_cons.mpr ⟨?_, hpw⟩
      intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hybs
      · exact h.1.1
      · exact lt_trans h.1.1 ((List.pairwise_cons.mp hpw).1 y hybs)

private lemma tightlySorted_nodup {xs : List ℕ} (h : tightlySorted xs = true) : xs.Nodup :=
  (tightlySorted_pairwise h).imp (fun hlt => ne_of_lt hlt)

private lemma ratioThree_cover {xs : List ℕ} {m : ℕ}
    (ht : tightlySorted xs = true)
    (hdvd : ∀ d ∈ xs, d ∣ m)
    (hhead : xs.head? = some 1)
    (hlast : xs.getLast? = some m) :
    ∀ x, 1 ≤ x → x ≤ m → ∃ d, d ∣ m ∧ d ≤ x ∧ x ≤ 3 * d := by
  have haux : ∀ (ys : List ℕ) (a : ℕ), tightlySorted (a :: ys) = true →
      (∀ d ∈ a :: ys, d ∣ m) → (a :: ys).getLast? = some m →
      ∀ x, a ≤ x → x ≤ m → ∃ d, d ∣ m ∧ d ≤ x ∧ x ≤ 3 * d := by
    intro ys
    induction ys with
    | nil =>
      intro a _ hd hl x hxa hxm
      simp only [List.getLast?_singleton, Option.some.injEq] at hl
      subst hl
      exact ⟨a, hd a (by simp), hxa, by omega⟩
    | cons b bs ih =>
      intro a ht' hd hl x hxa hxm
      simp only [tightlySorted, Bool.and_eq_true, decide_eq_true_eq] at ht'
      by_cases hxb : x < b
      · exact ⟨a, hd a (by simp), hxa, by omega⟩
      · exact ih b ht'.2 (fun d hdm => hd d (by simp [hdm])) (by simpa using hl) x (by omega) hxm
  cases xs with
  | nil => simp at hhead
  | cons a rest =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    exact haux rest 1 ht hdvd hlast

private def insertNat (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertNat x ys

private def sortNatList : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertNat x (sortNatList xs)

private def mulPowList (p : ℕ) : ℕ → List ℕ → List ℕ
  | 0, acc => acc
  | e + 1, acc => acc ++ mulPowList p e (acc.map (p * ·))

private def divList3 (p1 e1 p2 e2 p3 e3 : ℕ) : List ℕ :=
  sortNatList (mulPowList p3 e3 (mulPowList p2 e2 (mulPowList p1 e1 [1])))

private def divList4 (p1 e1 p2 e2 p3 e3 p4 e4 : ℕ) : List ℕ :=
  sortNatList (mulPowList p4 e4 (mulPowList p3 e3 (mulPowList p2 e2 (mulPowList p1 e1 [1]))))

private def checkBaseDivList (b ndivs k A : ℕ) (M ds : List ℕ) : Bool :=
  let pd := ds.filter (fun d => decide (d < b))
  let head := pd.take k
  let tail := pd.drop k
  let B0 := head.sum - A
  decide (ds.length = ndivs) &&
  tightlySorted ds &&
  decide (ds.head? = some 1) &&
  decide (ds.getLast? = some b) &&
  ds.all (fun d => decide (d ∣ b)) &&
  decide (A ≤ B0) &&
  decide (1 ≤ A) &&
  M.all (fun x => decide (x < A)) &&
  (List.range (B0 + 1)).all (fun x => decide (x ∈ M) || canSumList head x) &&
  checkTailExtend A B0 tail

private lemma checkBaseDivList_sound {b ndivs k A : ℕ} {M ds : List ℕ}
    (hb0 : b ≠ 0) (hcard : b.divisors.card = ndivs)
    (hchk : checkBaseDivList b ndivs k A M ds = true) :
    (1 ≤ A) ∧ (∀ x ∈ M, x < A) ∧
    (∀ x, 1 ≤ x → x ≤ b → ∃ d, d ∣ b ∧ d ≤ x ∧ x ≤ 3 * d) ∧
    (∀ x, x ≤ (∑ d ∈ b.properDivisors, d) - A → x ∉ M → IsSubsetSum b.properDivisors x) := by
  dsimp only [checkBaseDivList] at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hlen, htight⟩, hhead⟩, hlast⟩, hdvd⟩, hAB0⟩, hA1⟩, hMlt⟩, hrange⟩, htail⟩
  set pd := ds.filter (fun d => decide (d < b))
  set head := pd.take k
  set tail := pd.drop k
  set B0 := head.sum - A
  have hnd_ds : ds.Nodup := tightlySorted_nodup htight
  have hds_sub : ds.toFinset ⊆ b.divisors := by
    intro d hd
    exact Nat.mem_divisors.mpr ⟨hdvd d (List.mem_toFinset.mp hd), hb0⟩
  have hds_eq : ds.toFinset = b.divisors := by
    apply Finset.eq_of_subset_of_card_le hds_sub
    rw [List.toFinset_card_of_nodup hnd_ds, hlen, hcard]
  have hpd_eq : pd.toFinset = b.properDivisors := by
    ext d
    simp only [pd, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Nat.mem_properDivisors]
    constructor
    · intro ⟨h1, h2⟩; exact ⟨hdvd d h1, h2⟩
    · intro ⟨h1, h2⟩
      have hmem : d ∈ ds.toFinset := hds_eq ▸ Nat.mem_divisors.mpr ⟨h1, hb0⟩
      exact ⟨List.mem_toFinset.mp hmem, h2⟩
  have hnd_pd : pd.Nodup := hnd_ds.filter _
  have hpd_split : head ++ tail = pd := List.take_append_drop k pd
  have hnd_split : (head ++ tail).Nodup := hpd_split ▸ hnd_pd
  have hnd_head : head.Nodup := (List.nodup_append.mp hnd_split).1
  have hnd_tail : tail.Nodup := (List.nodup_append.mp hnd_split).2.1
  have hdisj_ht : ∀ x ∈ tail, x ∉ head.toFinset := by
    intro x hxt hxh
    exact (List.nodup_append.mp hnd_split).2.2 x (List.mem_toFinset.mp hxh) x hxt rfl
  have hcov_head_all : ∀ x, x ≤ B0 → x ∉ M → IsSubsetSum head.toFinset x := by
    intro x hx hxM
    have h1 := hrange x (by omega)
    rcases h1 with hm | hc
    · exact absurd hm hxM
    · exact canSumList_sound hnd_head hc
  have hcov_head_AB : ∀ x, A ≤ x → x ≤ B0 → IsSubsetSum head.toFinset x :=
    fun x hxA hxB => hcov_head_all x hxB (fun hm => by have := hMlt x hm; omega)
  have hcov_union := checkTailExtend_sound hnd_tail hdisj_ht hAB0 hcov_head_AB htail
  have hunion_eq : head.toFinset ∪ tail.toFinset = b.properDivisors := by
    rw [← hpd_eq, ← hpd_split, List.toFinset_append]
  have hsum_pd : ∑ d ∈ b.properDivisors, d = head.sum + tail.sum := by
    rw [← hpd_eq, List.sum_toFinset _ hnd_pd, ← hpd_split]
    simpa [List.sum_append]
  have hdense := ratioThree_cover htight hdvd hhead hlast
  refine ⟨hA1, hMlt, hdense, ?_⟩
  intro x hx hxM
  by_cases hxA : x < A
  · have hxB0 : x ≤ B0 := by omega
    have hsub : head.toFinset ⊆ b.properDivisors := by
      rw [← hunion_eq]; exact subset_union_left
    exact isSubsetSum_mono hsub (hcov_head_all x hxB0 hxM)
  · rw [← hunion_eq]
    have hB_eq : B0 + tail.sum = (∑ d ∈ b.properDivisors, d) - A := by
      rw [hsum_pd]; dsimp only [B0]; omega
    exact hcov_union x (by omega) (by omega)

private def checkCRS (u R q : ℕ) (ds : List ℕ) : Bool :=
  let ds' := ds.filter (fun d => decide (d ≤ R))
  strictlySorted ds' &&
  ds'.all (fun d => decide (d ∣ u)) &&
  (List.range q).all (fun r =>
    (List.range (R + 1)).any (fun s => decide (s % q = r) && canSumList ds' s))

private lemma checkCRS_sound {u R q : ℕ} {ds : List ℕ} (hu0 : u ≠ 0)
    (hchk : checkCRS u R q ds = true) :
    ∀ r < q, ∃ s ≤ R, s % q = r ∧ IsSubsetSum u.divisors s := by
  dsimp only [checkCRS] at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
    decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hss, hdvd⟩, hres⟩
  set ds' := ds.filter (fun d => decide (d ≤ R))
  have hnd : ds'.Nodup := strictlySorted_nodup hss
  have hsub : ds'.toFinset ⊆ u.divisors := by
    intro d hd
    exact Nat.mem_divisors.mpr ⟨hdvd d (List.mem_toFinset.mp hd), hu0⟩
  intro r hr
  obtain ⟨s, hsR, hmod, hcan⟩ := hres r hr
  exact ⟨s, by omega, hmod, isSubsetSum_mono hsub (canSumList_sound hnd hcan)⟩

private lemma crs_mono_dvd {u v R q : ℕ} (huv : u ∣ v) (hv0 : v ≠ 0)
    (hcrs : ∀ r < q, ∃ s ≤ R, s % q = r ∧ IsSubsetSum u.divisors s) :
    ∀ r < q, ∃ s ≤ R, s % q = r ∧ IsSubsetSum v.divisors s := by
  have hsub : u.divisors ⊆ v.divisors := fun d hd =>
    Nat.mem_divisors.mpr ⟨dvd_trans (Nat.mem_divisors.mp hd).1 huv, hv0⟩
  intro r hr
  obtain ⟨s, hsR, hmod, hss⟩ := hcrs r hr
  exact ⟨s, hsR, hmod, isSubsetSum_mono hsub hss⟩

/- ### Section 3: Universal scaling (CRS + fresh prime) and bridging to `n.Pseudoperfect` -/

private lemma properDivisors_mul_prime_decomp_gen {q e u : ℕ} (hq : q.Prime)
    (hcop : q.Coprime u) (hu : 0 < u) :
    (q * (q ^ e * u)).properDivisors = u.divisors ∪ (q ^ e * u).properDivisors.image (q * ·) ∧
    Disjoint u.divisors ((q ^ e * u).properDivisors.image (q * ·)) := by
  have hm0 : 0 < q ^ e * u := Nat.mul_pos (pow_pos hq.pos e) hu
  have hqm0 : 0 < q * (q ^ e * u) := Nat.mul_pos hq.pos hm0
  refine ⟨?_, ?_⟩
  · ext x
    simp only [Nat.mem_properDivisors, mem_union, Nat.mem_divisors, mem_image]
    constructor
    · intro ⟨hxdvd, hxlt⟩
      by_cases hqx : q ∣ x
      · obtain ⟨y, rfl⟩ := hqx
        right
        refine ⟨y, ⟨?_, ?_⟩, rfl⟩
        · exact (Nat.mul_dvd_mul_iff_left hq.pos).mp hxdvd
        · exact Nat.lt_of_mul_lt_mul_left hxlt
      · left
        refine ⟨?_, hu.ne'⟩
        have hqcopx : q.Coprime x := (hq.coprime_iff_not_dvd).mpr hqx
        have hqpowcop : (q * q ^ e).Coprime x :=
          (hqcopx.mul_left (hqcopx.pow_left e))
        have hxdvd' : x ∣ (q * q ^ e) * u := by simpa [mul_assoc] using hxdvd
        exact hqpowcop.symm.dvd_of_dvd_mul_left hxdvd'
    · intro h
      rcases h with ⟨hxu, _⟩ | ⟨d, ⟨hdm, hdlt⟩, rfl⟩
      · refine ⟨dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hxu (q ^ e)) q, ?_⟩
        have hle : x ≤ u := Nat.le_of_dvd hu hxu
        have h1 : 1 < q * q ^ e := by
          have hq2 : 2 ≤ q := hq.two_le
          have hqe : 1 ≤ q ^ e := Nat.one_le_pow e q hq.pos
          nlinarith
        have : u < q * (q ^ e * u) := by nlinarith
        exact hle.trans_lt this
      · exact ⟨Nat.mul_dvd_mul_left q hdm, Nat.mul_lt_mul_of_pos_left hdlt hq.pos⟩
  · rw [Finset.disjoint_left]
    intro x hxu hxim
    obtain ⟨hxdvd, _⟩ := Nat.mem_divisors.mp hxu
    obtain ⟨d, _, rfl⟩ := mem_image.mp hxim
    have hqu : q ∣ u := dvd_trans (dvd_mul_right q d) hxdvd
    exact hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hqu)

private lemma sum_properDivisors_mono_mul {m K : ℕ} (hm0 : 0 < m) (hK : 1 ≤ K) :
    ∑ d ∈ m.properDivisors, d ≤ ∑ d ∈ (m * K).properDivisors, d := by
  by_cases hK1 : K = 1
  · subst hK1; simp
  · have hsub : m.properDivisors ⊆ (m * K).properDivisors := by
      intro d hd
      obtain ⟨hdm, hdlt⟩ := Nat.mem_properDivisors.mp hd
      exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left hdm K,
        hdlt.trans (lt_mul_of_one_lt_right hm0 (by omega))⟩
    exact Finset.sum_le_sum_of_subset hsub

private lemma properDivisors_covers_crs_step {q e u A R : ℕ} {M : List ℕ}
    (hq : q.Prime) (hq3 : 3 ≤ q) (he : 1 ≤ e) (hcop : q.Coprime u) (hu : 2 ≤ u)
    (hMlt : ∀ x ∈ M, x < A)
    (hlo : R + q * A ≤ (∑ d ∈ (q ^ e * u).properDivisors, d) - A + 1)
    (h3A : 3 * A ≤ ∑ d ∈ (q ^ e * u).properDivisors, d)
    (hcrs : ∀ r < q, ∃ s ≤ R, s % q = r ∧ IsSubsetSum u.divisors s)
    (hIH : ∀ k, k ≤ (∑ d ∈ (q ^ e * u).properDivisors, d) - A → k ∉ M →
      IsSubsetSum (q ^ e * u).properDivisors k) :
    ∀ k, k ≤ (∑ d ∈ (q * (q ^ e * u)).properDivisors, d) - A → k ∉ M →
      IsSubsetSum (q * (q ^ e * u)).properDivisors k := by
  set m := q ^ e * u
  set S := ∑ d ∈ m.properDivisors, d
  set S' := ∑ d ∈ (q * m).properDivisors, d
  have hu0 : 0 < u := by omega
  have hm0 : 0 < m := Nat.mul_pos (pow_pos hq.pos e) hu0
  obtain ⟨hdecomp, hdisj⟩ := properDivisors_mul_prime_decomp_gen hq hcop hu0
  have hS'_eq : S' = (∑ d ∈ u.divisors, d) + q * S := by
    change ∑ d ∈ (q * m).properDivisors, d = _
    rw [hdecomp, sum_union hdisj, sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hq.pos h),
      ← mul_sum]
  have hsub_m : m.properDivisors ⊆ (q * m).properDivisors := by
    intro d hd
    obtain ⟨hdm, hdlt⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_right hdm q,
      hdlt.trans (lt_mul_of_one_lt_left hm0 hq.one_lt)⟩
  -- Show ∑ d ∈ u.divisors, d ≤ S
  have hsu_le_S : ∑ d ∈ u.divisors, d ≤ S := by
    have hcop_qe : (q ^ e).Coprime u := hcop.pow_left e
    have hsig_m : ∑ d ∈ m.divisors, d = (∑ d ∈ (q ^ e).divisors, d) * (∑ d ∈ u.divisors, d) :=
      hcop_qe.sum_divisors_mul
    have hsig_qe : q ^ e + 1 ≤ ∑ d ∈ (q ^ e).divisors, d := by
      rw [← powerSum_eq_sigma hq]
      cases e with
      | zero => omega
      | succ j =>
        have h1 : powerSum q (j + 1) = powerSum q j + q ^ (j + 1) := rfl
        have hp := powerSum_pos q j
        omega
    have hsig_u : u + 1 ≤ ∑ d ∈ u.divisors, d := by
      have hsub2 : ({1, u} : Finset ℕ) ⊆ u.divisors := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Nat.mem_divisors.mpr ⟨one_dvd u, hu0.ne'⟩
        · exact Nat.mem_divisors.mpr ⟨dvd_rfl, hu0.ne'⟩
      have hsum2 := Finset.sum_le_sum_of_subset (f := fun d : ℕ => d) hsub2
      rw [sum_pair (by omega : (1 : ℕ) ≠ u)] at hsum2
      omega
    have hS_eq : ∑ d ∈ m.divisors, d = S + m :=
      Nat.sum_divisors_eq_sum_properDivisors_add_self
    have hge1 : (q ^ e + 1) * (∑ d ∈ u.divisors, d) ≤ S + q ^ e * u := by
      calc (q ^ e + 1) * (∑ d ∈ u.divisors, d)
          ≤ (∑ d ∈ (q ^ e).divisors, d) * (∑ d ∈ u.divisors, d) := Nat.mul_le_mul_right _ hsig_qe
        _ = ∑ d ∈ m.divisors, d := hsig_m.symm
        _ = S + q ^ e * u := hS_eq
    have hge2 : q ^ e * u + (∑ d ∈ u.divisors, d) ≤ (q ^ e + 1) * (∑ d ∈ u.divisors, d) := by
      have h1 : q ^ e * u ≤ q ^ e * (∑ d ∈ u.divisors, d) := Nat.mul_le_mul_left _ (by omega)
      calc q ^ e * u + (∑ d ∈ u.divisors, d)
          ≤ q ^ e * (∑ d ∈ u.divisors, d) + (∑ d ∈ u.divisors, d) := Nat.add_le_add_right h1 _
        _ = (q ^ e + 1) * (∑ d ∈ u.divisors, d) := by ring
    omega
  have hhalf_cov : ∀ k, k ≤ S' / 2 → k ∉ M → IsSubsetSum (q * m).properDivisors k := by
    intro k hk hkM
    by_cases h1 : k ≤ S - A
    · exact isSubsetSum_mono hsub_m (hIH k h1 hkM)
    · have hklo : R + q * A ≤ k := by omega
      obtain ⟨s, hsR, hmod, T1, hT1, hsum1⟩ := hcrs (k % q) (Nat.mod_lt k hq.pos)
      have hsq : q ∣ k - s := by
        have hks : s ≤ k := by omega
        have hdm1 := Nat.div_add_mod k q
        have hdm2 := Nat.div_add_mod s q
        refine ⟨k / q - s / q, ?_⟩
        rw [Nat.mul_sub_left_distrib]
        omega
      obtain ⟨t, ht_eq⟩ := hsq
      have ht_lo : A ≤ t := by
        have : q * A ≤ q * t := by omega
        exact Nat.le_of_mul_le_mul_left this hq.pos
      have ht_hi : t ≤ S - A := by
        have h2qt : 2 * (q * t) ≤ S' := by omega
        have hsu_bd : (∑ d ∈ u.divisors, d) + 2 * q * A ≤ q * S := by
          have h2q3 : 2 * q * A ≤ (q - 1) * S := by
            calc 2 * q * A ≤ 3 * (q - 1) * A := Nat.mul_le_mul_right A (by omega)
              _ = (q - 1) * (3 * A) := by ring
              _ ≤ (q - 1) * S := Nat.mul_le_mul_left (q - 1) h3A
          have hqS : S + (q - 1) * S = q * S := by
            have hq1 : 1 + (q - 1) = q := by omega
            calc S + (q - 1) * S = (1 + (q - 1)) * S := by ring
              _ = q * S := by rw [hq1]
          omega
        have hqt_le : q * t ≤ q * (S - A) := by
          have hqsub : q * (S - A) = q * S - q * A := Nat.mul_sub_left_distrib q S A
          have hqAS : q * A ≤ q * S := Nat.mul_le_mul_left q (by omega)
          have h2qA : 2 * q * A = 2 * (q * A) := by ring
          omega
        exact Nat.le_of_mul_le_mul_left hqt_le hq.pos
      have htM : t ∉ M := fun hm => by have := hMlt t hm; omega
      obtain ⟨T2, hT2, hsum2⟩ := hIH t ht_hi htM
      refine ⟨T1 ∪ T2.image (q * ·), ?_, ?_⟩
      · rw [hdecomp]
        exact union_subset_union hT1 (image_subset_image hT2)
      · have hd12 : Disjoint T1 (T2.image (q * ·)) :=
          Disjoint.mono hT1 (image_subset_image hT2) hdisj
        rw [sum_union hd12, sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hq.pos h),
          ← mul_sum, hsum1, hsum2]
        omega
  intro k hk hkM
  by_cases hh : k ≤ S' / 2
  · exact hhalf_cov k hh hkM
  · have hk'le : S' - k ≤ S' / 2 := by omega
    have hk'A : A ≤ S' - k := by omega
    have hk'M : S' - k ∉ M := fun hm => by have := hMlt (S' - k) hm; omega
    have hcompl := isSubsetSum_compl (hhalf_cov (S' - k) hk'le hk'M)
    have heq : S' - (S' - k) = k := by omega
    simpa [S', heq] using hcompl

private lemma properDivisors_covers_crs_pow {q e0 e u A R : ℕ} {M : List ℕ}
    (hq : q.Prime) (hq3 : 3 ≤ q) (he0 : 1 ≤ e0) (he : e0 ≤ e) (hcop : q.Coprime u) (hu : 2 ≤ u)
    (hMlt : ∀ x ∈ M, x < A)
    (hlo : R + q * A ≤ (∑ d ∈ (q ^ e0 * u).properDivisors, d) - A + 1)
    (h3A : 3 * A ≤ ∑ d ∈ (q ^ e0 * u).properDivisors, d)
    (hcrs : ∀ r < q, ∃ s ≤ R, s % q = r ∧ IsSubsetSum u.divisors s)
    (hbase : ∀ k, k ≤ (∑ d ∈ (q ^ e0 * u).properDivisors, d) - A → k ∉ M →
      IsSubsetSum (q ^ e0 * u).properDivisors k) :
    ∀ k, k ≤ (∑ d ∈ (q ^ e * u).properDivisors, d) - A → k ∉ M →
      IsSubsetSum (q ^ e * u).properDivisors k := by
  induction he with
  | refl => exact hbase
  | @step j hle ih =>
    have hle' : e0 ≤ j := hle
    have hj1 : 1 ≤ j := le_trans he0 hle'
    have hmono : ∑ d ∈ (q ^ e0 * u).properDivisors, d ≤ ∑ d ∈ (q ^ j * u).properDivisors, d := by
      have heq : q ^ j * u = (q ^ e0 * u) * q ^ (j - e0) := by
        have hadd : e0 + (j - e0) = j := by omega
        calc q ^ j * u = q ^ (e0 + (j - e0)) * u := by rw [hadd]
          _ = (q ^ e0 * q ^ (j - e0)) * u := by rw [pow_add]
          _ = (q ^ e0 * u) * q ^ (j - e0) := by ring
      rw [heq]
      exact sum_properDivisors_mono_mul (Nat.mul_pos (pow_pos hq.pos e0) (by omega))
        (Nat.one_le_pow _ _ hq.pos)
    have hstep := properDivisors_covers_crs_step hq hq3 hj1 hcop hu hMlt
      (by omega) (by omega) hcrs ih
    have heq : q ^ (j + 1) * u = q * (q ^ j * u) := by rw [pow_succ']; ring
    rw [heq]
    exact hstep

/- Fresh prime scaling: Version 1 (shift by at most r, for small q) -/
private lemma properDivisors_covers_fresh_small {c q e A r : ℕ} {M : List ℕ}
    (hq : q.Prime) (hq7 : 7 ≤ q) (hcop : q.Coprime c) (hc0 : 0 < c)
    (hMlt : ∀ x ∈ M, x < A)
    (hshift : ∀ t ∈ M, ∃ j ∈ List.range (r + 1), 1 ≤ j ∧ j ≤ t ∧ t - j ∉ M)
    (h3c : 3 * c ≤ 2 * ∑ d ∈ c.divisors, d)
    (h4A : 4 * A ≤ ∑ d ∈ c.properDivisors, d)
    (hq_bd : (r + 1) * q ≤ (∑ d ∈ c.properDivisors, d) - 2 * A + 1)
    (hbase : ∀ k, k ≤ (∑ d ∈ c.properDivisors, d) - A → k ∉ M → IsSubsetSum c.properDivisors k) :
    ∀ k, k ≤ (∑ d ∈ (q ^ e * c).properDivisors, d) - A → k ∉ M →
      IsSubsetSum (q ^ e * c).properDivisors k := by
  set S0 := ∑ d ∈ c.properDivisors, d
  have hsig_c : ∑ d ∈ c.divisors, d = S0 + c := Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hsig_le : ∑ d ∈ c.divisors, d ≤ 3 * S0 := by omega
  induction e with
  | zero => simpa using hbase
  | succ j ih =>
    have heq : q ^ (j + 1) * c = q * (q ^ j * c) := by rw [pow_succ']; ring
    rw [heq]
    set m := q ^ j * c
    set S := ∑ d ∈ m.properDivisors, d
    set S' := ∑ d ∈ (q * m).properDivisors, d
    have hm0 : 0 < m := Nat.mul_pos (pow_pos hq.pos j) hc0
    obtain ⟨hdecomp, hdisj⟩ := properDivisors_mul_prime_decomp_gen hq hcop hc0
    have hS'_eq : S' = (∑ d ∈ c.divisors, d) + q * S := by
      change ∑ d ∈ (q * m).properDivisors, d = _
      rw [hdecomp, sum_union hdisj, sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hq.pos h),
        ← mul_sum]
    have hsub_m : m.properDivisors ⊆ (q * m).properDivisors := by
      intro d hd
      obtain ⟨hdm, hdlt⟩ := Nat.mem_properDivisors.mp hd
      exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_right hdm q,
        hdlt.trans (lt_mul_of_one_lt_left hm0 hq.one_lt)⟩
    have hS0_le : S0 ≤ S := by
      have : m = c * q ^ j := by dsimp only [m]; ring
      rw [show S = ∑ d ∈ m.properDivisors, d from rfl, this]
      exact sum_properDivisors_mono_mul hc0 (Nat.one_le_pow j q hq.pos)
    have hc_sub : c.properDivisors ⊆ c.divisors := Nat.properDivisors_subset_divisors
    have hhalf : ∀ k, k ≤ S' / 2 → k ∉ M → IsSubsetSum (q * m).properDivisors k := by
      intro k hk hkM
      by_cases h1 : k ≤ S - A
      · exact isSubsetSum_mono hsub_m (ih k h1 hkM)
      · set t := (k - A) / q
        set s := A + (k - A) % q
        have hdm : q * t + (k - A) % q = k - A := Nat.div_add_mod (k - A) q
        have hmod : (k - A) % q < q := Nat.mod_lt _ hq.pos
        have hkA : A ≤ k := by omega
        have hks : s + q * t = k := by dsimp only [s]; omega
        have ht_hi : t ≤ S - A := by
          have h2 : (∑ d ∈ c.divisors, d) + 2 * q * A ≤ q * S := by
            have hA4 : 4 * A ≤ S := le_trans h4A hS0_le
            have hsig3 : ∑ d ∈ c.divisors, d ≤ 3 * S := le_trans hsig_le (by omega)
            have h2q : 2 * ((∑ d ∈ c.divisors, d) + 2 * q * A) ≤ (q + 6) * S := by
              have hqA : 4 * q * A ≤ q * S := by
                calc 4 * q * A = q * (4 * A) := by ring
                  _ ≤ q * S := Nat.mul_le_mul_left q hA4
              calc 2 * ((∑ d ∈ c.divisors, d) + 2 * q * A)
                  = 2 * (∑ d ∈ c.divisors, d) + 4 * q * A := by ring
                _ ≤ 6 * S + q * S := by omega
                _ = (q + 6) * S := by ring
            have hq6 : (q + 6) * S ≤ 2 * q * S := Nat.mul_le_mul_right S (by omega)
            have : 2 * ((∑ d ∈ c.divisors, d) + 2 * q * A) ≤ 2 * (q * S) := by
              calc 2 * ((∑ d ∈ c.divisors, d) + 2 * q * A) ≤ (q + 6) * S := h2q
                _ ≤ 2 * q * S := hq6
                _ = 2 * (q * S) := by ring
            omega
          have hqt : q * t ≤ q * (S - A) := by
            have hqsub : q * (S - A) = q * S - q * A := Nat.mul_sub_left_distrib q S A
            have hqAS : q * A ≤ q * S := Nat.mul_le_mul_left q (by omega)
            have h2qA : 2 * q * A = 2 * (q * A) := by ring
            omega
          exact Nat.le_of_mul_le_mul_left hqt hq.pos
        by_cases htM : t ∈ M
        · obtain ⟨dsh, hdsh_mem, hdsh1, hdsht, htshM⟩ := hshift t htM
          have hdshr : dsh ≤ r := by
            have := List.mem_range.mp hdsh_mem; omega
          set s' := s + dsh * q
          set t' := t - dsh
          have hs'le : s' ≤ S0 - A := by
            have h1 : (dsh + 1) * q ≤ (r + 1) * q := Nat.mul_le_mul_right q (by omega)
            have h2 : dsh * q + q = (dsh + 1) * q := by ring
            dsimp only [s', s]; omega
          have hs'M : s' ∉ M := fun hm => by have := hMlt s' hm; dsimp only [s', s] at *; omega
          obtain ⟨T1, hT1, hsum1⟩ := isSubsetSum_mono hc_sub (hbase s' hs'le hs'M)
          obtain ⟨T2, hT2, hsum2⟩ := ih t' (by omega) htshM
          refine ⟨T1 ∪ T2.image (q * ·), ?_, ?_⟩
          · rw [hdecomp]; exact union_subset_union hT1 (image_subset_image hT2)
          · have hd12 : Disjoint T1 (T2.image (q * ·)) :=
              Disjoint.mono hT1 (image_subset_image hT2) hdisj
            rw [sum_union hd12, sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hq.pos h),
              ← mul_sum, hsum1, hsum2]
            have hmul : dsh * q + q * (t - dsh) = q * t := by
              rw [Nat.mul_sub_left_distrib]
              have hcomm : dsh * q = q * dsh := by ring
              have hle : q * dsh ≤ q * t := Nat.mul_le_mul_left q hdsht
              omega
            dsimp only [s', t']; omega
        · have hsle : s ≤ S0 - A := by
            have h1 : 1 * q ≤ (r + 1) * q := Nat.mul_le_mul_right q (by omega)
            dsimp only [s]; omega
          have hsM : s ∉ M := fun hm => by have := hMlt s hm; dsimp only [s] at *; omega
          obtain ⟨T1, hT1, hsum1⟩ := isSubsetSum_mono hc_sub (hbase s hsle hsM)
          obtain ⟨T2, hT2, hsum2⟩ := ih t ht_hi htM
          refine ⟨T1 ∪ T2.image (q * ·), ?_, ?_⟩
          · rw [hdecomp]; exact union_subset_union hT1 (image_subset_image hT2)
          · have hd12 : Disjoint T1 (T2.image (q * ·)) :=
              Disjoint.mono hT1 (image_subset_image hT2) hdisj
            rw [sum_union hd12, sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hq.pos h),
              ← mul_sum, hsum1, hsum2]
            exact hks
    intro k hk hkM
    by_cases hh : k ≤ S' / 2
    · exact hhalf k hh hkM
    · have hk'le : S' - k ≤ S' / 2 := by omega
      have hk'A : A ≤ S' - k := by omega
      have hk'M : S' - k ∉ M := fun hm => by have := hMlt (S' - k) hm; omega
      have hcompl := isSubsetSum_compl (hhalf (S' - k) hk'le hk'M)
      have heq : S' - (S' - k) = k := by omega
      simpa [S', heq] using hcompl

/- Fresh prime scaling: Version 2 (gap-jumping, for arbitrarily large p5 when M has gap >= 3) -/
private lemma properDivisors_covers_fresh_jump {c q e A : ℕ} {M : List ℕ}
    (hq : q.Prime) (hq7 : 7 ≤ q) (hcop : q.Coprime c) (hc0 : 0 < c)
    (hdef : c.Deficient)
    (hMlt : ∀ x ∈ M, x < A)
    (hMgap : ∀ t ∈ M, 2 ≤ t ∧ t - 1 ∉ M ∧ t - 2 ∉ M)
    (h3c : 3 * c ≤ 2 * ∑ d ∈ c.divisors, d)
    (h4A : 4 * A ≤ ∑ d ∈ c.properDivisors, d)
    (hq1 : q ≤ (∑ d ∈ c.properDivisors, d) - 2 * A + 1)
    (hq2 : 2 * q ≤ (∑ d ∈ c.divisors, d) - 2 * A + 1)
    (hq_or : 2 * q ≤ (∑ d ∈ c.properDivisors, d) - 2 * A + 1 ∨
      (2 * c - ∑ d ∈ c.divisors, d) + 2 * A ≤ q + 1)
    (hbase : ∀ k, k ≤ (∑ d ∈ c.properDivisors, d) - A → k ∉ M → IsSubsetSum c.properDivisors k) :
    ∀ k, k ≤ (∑ d ∈ (q ^ e * c).properDivisors, d) - A → k ∉ M →
      IsSubsetSum (q ^ e * c).properDivisors k := by
  set S0 := ∑ d ∈ c.properDivisors, d
  set sigc := ∑ d ∈ c.divisors, d
  have hsig_c : sigc = S0 + c := Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hsig_lt : sigc < 2 * c := deficient_sum_divisors hdef
  have hsig_le : sigc ≤ 3 * S0 := by omega
  have hc_sub : c.properDivisors ⊆ c.divisors := Nat.properDivisors_subset_divisors
  have hc_div_cov : ∀ y, (A ≤ y ∧ y ≤ S0 - A) ∨ (c + A ≤ y ∧ y ≤ sigc - A) →
      IsSubsetSum c.divisors y := by
    intro y hy
    rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact isSubsetSum_mono hc_sub (hbase y h2 (fun hm => by have := hMlt y hm; omega))
    · have hyc_le : y - c ≤ S0 - A := by omega
      have hyc_M : y - c ∉ M := fun hm => by have := hMlt (y - c) hm; omega
      obtain ⟨T, hT, hsum⟩ := hbase (y - c) hyc_le hyc_M
      have hcnot : c ∉ T := fun h => (Nat.mem_properDivisors.mp (hT h)).2.ne rfl
      refine ⟨insert c T, ?_, ?_⟩
      · intro x hx
        simp only [mem_insert] at hx
        rcases hx with rfl | hxT
        · exact Nat.mem_divisors.mpr ⟨dvd_rfl, hc0.ne'⟩
        · exact hc_sub (hT hxT)
      · rw [sum_insert hcnot, hsum]; omega
  induction e with
  | zero => simpa using hbase
  | succ j ih =>
    have heq : q ^ (j + 1) * c = q * (q ^ j * c) := by rw [pow_succ']; ring
    rw [heq]
    set m := q ^ j * c
    set S := ∑ d ∈ m.properDivisors, d
    set S' := ∑ d ∈ (q * m).properDivisors, d
    have hm0 : 0 < m := Nat.mul_pos (pow_pos hq.pos j) hc0
    obtain ⟨hdecomp, hdisj⟩ := properDivisors_mul_prime_decomp_gen hq hcop hc0
    have hS'_eq : S' = sigc + q * S := by
      change ∑ d ∈ (q * m).properDivisors, d = _
      rw [hdecomp, sum_union hdisj, sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hq.pos h),
        ← mul_sum]
    have hsub_m : m.properDivisors ⊆ (q * m).properDivisors := by
      intro d hd
      obtain ⟨hdm, hdlt⟩ := Nat.mem_properDivisors.mp hd
      exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_right hdm q,
        hdlt.trans (lt_mul_of_one_lt_left hm0 hq.one_lt)⟩
    have hS0_le : S0 ≤ S := by
      have : m = c * q ^ j := by dsimp only [m]; ring
      rw [show S = ∑ d ∈ m.properDivisors, d from rfl, this]
      exact sum_properDivisors_mono_mul hc0 (Nat.one_le_pow j q hq.pos)
    have hhalf : ∀ k, k ≤ S' / 2 → k ∉ M → IsSubsetSum (q * m).properDivisors k := by
      intro k hk hkM
      by_cases h1 : k ≤ S - A
      · exact isSubsetSum_mono hsub_m (ih k h1 hkM)
      · set t := (k - A) / q
        set s := A + (k - A) % q
        have hdm : q * t + (k - A) % q = k - A := Nat.div_add_mod (k - A) q
        have hmod : (k - A) % q < q := Nat.mod_lt _ hq.pos
        have hkA : A ≤ k := by omega
        have hks : s + q * t = k := by dsimp only [s]; omega
        have ht_hi : t ≤ S - A := by
          have h2 : sigc + 2 * q * A ≤ q * S := by
            have hA4 : 4 * A ≤ S := le_trans h4A hS0_le
            have hsig3 : sigc ≤ 3 * S := le_trans hsig_le (by omega)
            have hqA : 4 * q * A ≤ q * S := by
              calc 4 * q * A = q * (4 * A) := by ring
                _ ≤ q * S := Nat.mul_le_mul_left q hA4
            have h2q : 2 * (sigc + 2 * q * A) ≤ (q + 6) * S := by
              calc 2 * (sigc + 2 * q * A) = 2 * sigc + 4 * q * A := by ring
                _ ≤ 6 * S + q * S := by omega
                _ = (q + 6) * S := by ring
            have hq6 : (q + 6) * S ≤ 2 * (q * S) := by
              calc (q + 6) * S ≤ (2 * q) * S := Nat.mul_le_mul_right S (by omega)
                _ = 2 * (q * S) := by ring
            omega
          have hqt : q * t ≤ q * (S - A) := by
            have hqsub : q * (S - A) = q * S - q * A := Nat.mul_sub_left_distrib q S A
            have hqAS : q * A ≤ q * S := Nat.mul_le_mul_left q (by omega)
            have h2qA : 2 * q * A = 2 * (q * A) := by ring
            omega
          exact Nat.le_of_mul_le_mul_left hqt hq.pos
        have combine : ∀ s' t', IsSubsetSum c.divisors s' → t' ≤ S - A → t' ∉ M →
            s' + q * t' = k → IsSubsetSum (q * m).properDivisors k := by
          intro s' t' ⟨T1, hT1, hsum1⟩ ht'le ht'M heqk
          obtain ⟨T2, hT2, hsum2⟩ := ih t' ht'le ht'M
          refine ⟨T1 ∪ T2.image (q * ·), ?_, ?_⟩
          · rw [hdecomp]; exact union_subset_union hT1 (image_subset_image hT2)
          · have hd12 : Disjoint T1 (T2.image (q * ·)) :=
              Disjoint.mono hT1 (image_subset_image hT2) hdisj
            rw [sum_union hd12, sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hq.pos h),
              ← mul_sum, hsum1, hsum2]
            exact heqk
        by_cases htM : t ∈ M
        · obtain ⟨ht2, ht1M, ht2M⟩ := hMgap t htM
          have hqt1 : q ≤ q * t := by
            calc q = q * 1 := by ring
              _ ≤ q * t := Nat.mul_le_mul_left q (by omega)
          have hqt2 : 2 * q ≤ q * t := by
            calc 2 * q = q * 2 := by ring
              _ ≤ q * t := Nat.mul_le_mul_left q ht2
          by_cases hsq1 : s + q ≤ S0 - A
          · exact combine (s + q) (t - 1) (hc_div_cov (s + q) (Or.inl ⟨by omega, hsq1⟩))
              (by omega) ht1M (by
                have : q * (t - 1) = q * t - q := by rw [Nat.mul_sub_left_distrib, mul_one]
                omega)
          · by_cases hsq2 : c + A ≤ s + q
            · exact combine (s + q) (t - 1)
                (hc_div_cov (s + q) (Or.inr ⟨hsq2, by dsimp only [s]; omega⟩))
                (by omega) ht1M (by
                  have : q * (t - 1) = q * t - q := by rw [Nat.mul_sub_left_distrib, mul_one]
                  omega)
            · have hgap_bd : (2 * c - sigc) + 2 * A ≤ q + 1 := by
                rcases hq_or with hsmall | hbig
                · exfalso; dsimp only [s] at hsq1; omega
                · exact hbig
              exact combine (s + 2 * q) (t - 2)
                (hc_div_cov (s + 2 * q) (Or.inr ⟨by omega, by omega⟩))
                (by omega) ht2M (by
                  have : q * (t - 2) = q * t - 2 * q := by
                    rw [Nat.mul_sub_left_distrib]; ring
                  omega)
        · exact combine s t (hc_div_cov s (Or.inl ⟨by dsimp only [s]; omega, by dsimp only [s]; omega⟩))
            ht_hi htM hks
    intro k hk hkM
    by_cases hh : k ≤ S' / 2
    · exact hhalf k hh hkM
    · have hk'le : S' - k ≤ S' / 2 := by omega
      have hk'A : A ≤ S' - k := by omega
      have hk'M : S' - k ∉ M := fun hm => by have := hMlt (S' - k) hm; omega
      have hcompl := isSubsetSum_compl (hhalf (S' - k) hk'le hk'M)
      have heq : S' - (S' - k) = k := by omega
      simpa [S', heq] using hcompl

/- Generalized dense divisor scaling: ratio <= R0 on m0 -> ratio <= R0 + 1 on m0 * K
   whenever every prime factor of K is <= R0 * m0 -/
private lemma dense_divisors_mul_gen {m0 K R0 : ℕ} (hm0 : 1 ≤ m0) (hR0 : 2 ≤ R0)
    (hK : 0 < K) (hKfac : ∀ p ∈ K.primeFactors, p ≤ R0 * m0)
    (hbase : ∀ x, 1 ≤ x → x ≤ m0 → ∃ d, d ∣ m0 ∧ d ≤ x ∧ x ≤ R0 * d) :
    ∀ x, 1 ≤ x → x ≤ m0 * K → ∃ d, d ∣ m0 * K ∧ d ≤ x ∧ x ≤ (R0 + 1) * d := by
  have hbase_ext : ∀ x, 1 ≤ x → x ≤ R0 * m0 → ∃ d, d ∣ m0 ∧ d ≤ x ∧ x ≤ R0 * d := by
    intro x hx1 hxR
    by_cases hxm : x ≤ m0
    · exact hbase x hx1 hxm
    · exact ⟨m0, dvd_rfl, by omega, hxR⟩
  induction K using Nat.strong_induction_on with
  | h K ih =>
    intro x hx1 hxK
    by_cases hx0 : x ≤ R0 * m0
    · obtain ⟨d, hdm0, h1, h2⟩ := hbase_ext x hx1 hx0
      exact ⟨d, dvd_mul_of_dvd_left hdm0 K, h1, by nlinarith⟩
    · have hK1 : 1 < K := by nlinarith
      obtain ⟨q, hq, hqK⟩ := Nat.exists_prime_and_dvd hK1.ne'
      have hqR : q ≤ R0 * m0 := hKfac q (Nat.mem_primeFactors.mpr ⟨hq, hqK, hK.ne'⟩)
      obtain ⟨K', rfl⟩ := hqK
      have hK'pos : 0 < K' := Nat.pos_of_mul_pos_left hK
      have hK'lt : K' < q * K' := lt_mul_of_one_lt_left hK'pos hq.one_lt
      have hK'f : ∀ p ∈ K'.primeFactors, p ≤ R0 * m0 := by
        intro p hp
        have := Nat.mem_primeFactors.mp hp
        exact hKfac p (Nat.mem_primeFactors.mpr ⟨this.1, dvd_mul_of_dvd_right this.2.1 q, hK.ne'⟩)
      by_cases hxK' : x ≤ m0 * K'
      · obtain ⟨d, hd, h1, h2⟩ := ih K' hK'lt hK'pos hK'f x hx1 hxK'
        refine ⟨d, ?_, h1, h2⟩
        rw [show m0 * (q * K') = q * (m0 * K') by ring]
        exact dvd_mul_of_dvd_right hd q
      · by_cases hxRK' : x ≤ R0 * (m0 * K')
        · refine ⟨m0 * K', ?_, by omega, by nlinarith⟩
          exact ⟨q, by ring⟩
        · set c := q * K'
          set y := x / c
          have hcpos : 0 < c := hK
          have hy1 : 1 ≤ y := by
            have hc_lt : c < x := by
              have : q * K' ≤ (R0 * m0) * K' := Nat.mul_le_mul_right K' hqR
              have : (R0 * m0) * K' = R0 * (m0 * K') := by ring
              omega
            exact Nat.div_pos hc_lt.le hcpos
          have hym0 : y ≤ m0 := by
            have hxc : x ≤ c * m0 := by
              have hcomm : m0 * (q * K') = c * m0 := by dsimp only [c]; ring
              rw [← hcomm]; exact hxK
            exact (Nat.div_le_iff_le_mul_add_pred hcpos).mpr (by omega)
          obtain ⟨d, hdm0, hd1, hd2⟩ := hbase y hy1 hym0
          have hdpos : 1 ≤ d := by
            by_contra! h0
            have : d = 0 := by omega
            subst this; omega
          refine ⟨d * c, Nat.mul_dvd_mul hdm0 dvd_rfl, ?_, ?_⟩
          · calc d * c ≤ y * c := Nat.mul_le_mul_right c hd1
              _ ≤ x := Nat.div_mul_le_self x c
          · have hmod : c * y + x % c = x := Nat.div_add_mod x c
            have hmlt := Nat.mod_lt x hcpos
            have h1 : y + 1 ≤ (R0 + 1) * d := by
              have : (R0 + 1) * d = R0 * d + d := by ring
              omega
            have h2 : c * (y + 1) ≤ c * ((R0 + 1) * d) := Nat.mul_le_mul_left c h1
            have h3 : x < c * (y + 1) := by
              have : c * (y + 1) = c * y + c := by ring
              omega
            have h4 : c * ((R0 + 1) * d) = (R0 + 1) * (d * c) := by ring
            omega

/- Bridging to n.Pseudoperfect for H1: ratio <= 5, handles BOTH d = 2 and d >= 6 automatically -/
set_option maxHeartbeats 800000 in
private lemma pseudoperfect_of_bridge_H1 {m p6 e6 A : ℕ} {M : List ℕ}
    (hm15k : 15000 ≤ m) (hA1 : 1 ≤ A) (hA55 : A ≤ 55) (hMlt : ∀ x ∈ M, x < A)
    (hp6 : p6.Prime) (hp6_17 : 17 ≤ p6) (hcop : m.Coprime p6) (he6 : 1 ≤ e6)
    (hm_odd : Odd m) (h4sig : 4 ∣ ∑ d ∈ m.divisors, d)
    (hab : (m * p6 ^ e6).Abundant)
    (hdef_m : m.Deficient)
    (hdef_prev : (m * p6 ^ (e6 - 1)).Deficient)
    (hcov_m : ∀ k, k ≤ (∑ d ∈ m.properDivisors, d) - A → k ∉ M → IsSubsetSum m.properDivisors k)
    (hdense : ∀ x, 1 ≤ x → x ≤ m → ∃ d, d ∣ m ∧ d ≤ x ∧ x ≤ 5 * d)
    (hdeltaM : (∑ d ∈ (m * p6 ^ e6).divisors, d) - 2 * (m * p6 ^ e6) ∉ M) :
    (m * p6 ^ e6).Pseudoperfect := by
  set n := m * p6 ^ e6
  set sm := ∑ d ∈ m.divisors, d
  set sn := ∑ d ∈ n.divisors, d
  set S := ∑ d ∈ m.properDivisors, d
  have hm0 : 0 < m := by omega
  have hn0 : 0 < n := Nat.mul_pos hm0 (pow_pos hp6.pos e6)
  have hS_eq : sm = S + m := Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hsm_lt : sm < 2 * m := deficient_sum_divisors hdef_m
  have hsn_gt : 2 * n < sn := Nat.abundant_iff_sum_divisors.mp hab
  have hcop_n : m.Coprime (p6 ^ e6) := hcop.pow_right e6
  have hsn_eq : sn = sm * powerSum p6 e6 := by
    change ∑ d ∈ (m * p6 ^ e6).divisors, d = _
    rw [hcop_n.sum_divisors_mul, powerSum_eq_sigma hp6]
  have hdelta_lt : sn - 2 * n < sm := by
    have hprev_lt : ∑ d ∈ (m * p6 ^ (e6 - 1)).divisors, d < 2 * (m * p6 ^ (e6 - 1)) :=
      deficient_sum_divisors hdef_prev
    have hcop_prev : m.Coprime (p6 ^ (e6 - 1)) := hcop.pow_right (e6 - 1)
    have hsprev_eq : ∑ d ∈ (m * p6 ^ (e6 - 1)).divisors, d = sm * powerSum p6 (e6 - 1) := by
      rw [hcop_prev.sum_divisors_mul, powerSum_eq_sigma hp6]
    have hrec : powerSum p6 e6 = 1 + p6 * powerSum p6 (e6 - 1) := by
      cases e6 with
      | zero => omega
      | succ j => simpa using powerSum_succ_eq p6 j
    have hpow_eq : p6 ^ e6 = p6 * p6 ^ (e6 - 1) := by
      cases e6 with
      | zero => omega
      | succ j => simp [pow_succ']
    rw [hsn_eq, hrec, mul_add, mul_one, ← mul_assoc, mul_comm sm p6, mul_assoc, ← hsprev_eq]
    have h2n : 2 * n = p6 * (2 * (m * p6 ^ (e6 - 1))) := by
      change 2 * (m * p6 ^ e6) = _
      rw [hpow_eq]; ring
    rw [h2n]
    have h1 : p6 * (∑ d ∈ (m * p6 ^ (e6 - 1)).divisors, d) < p6 * (2 * (m * p6 ^ (e6 - 1))) :=
      Nat.mul_lt_mul_of_pos_left hprev_lt hp6.pos
    omega
  -- Show 32 * m < 17 * sm (from p6 >= 17 and n abundant)
  have hratio : 32 * m < 17 * sm := by
    have hps := powerSum_step_le_ceil (p := p6) (b := 17) (e := e6) (by decide) hp6_17
    have h1 : 2 * (m * p6 ^ e6) * 16 < sm * powerSum p6 e6 * 16 := by
      rw [← hsn_eq]
      exact Nat.mul_lt_mul_of_pos_right hsn_gt (by decide)
    have h2 : sm * (powerSum p6 e6 * 16) ≤ sm * (17 * p6 ^ e6) :=
      Nat.mul_le_mul_left sm hps
    have h3 : (32 * m) * p6 ^ e6 < (17 * sm) * p6 ^ e6 := by linarith
    exact Nat.lt_of_mul_lt_mul_right h3
  set delta := sn - 2 * n
  have hm_sub : m.properDivisors ⊆ n.properDivisors := by
    intro d hd
    obtain ⟨hdm, hdlt⟩ := Nat.mem_properDivisors.mp hd
    have hmn : m < n := lt_mul_of_one_lt_right hm0 (one_lt_pow₀ hp6.one_lt (by omega))
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left hdm _, hdlt.trans hmn⟩
  -- Key bound: (2*m - sm) * p6 < 2 * m
  have hd_p6_lt : (2 * m - sm) * p6 < 2 * m := by
    have hps := powerSum_mul_sub_lt hp6.two_le e6
    have h1 : 2 * (m * p6 ^ e6) * (p6 - 1) < sm * powerSum p6 e6 * (p6 - 1) := by
      rw [← hsn_eq]; exact Nat.mul_lt_mul_of_pos_right hsn_gt (by omega)
    have h2 : sm * (powerSum p6 e6 * (p6 - 1)) < sm * p6 ^ (e6 + 1) :=
      Nat.mul_lt_mul_of_pos_left hps (by omega)
    have h3 : (2 * m * (p6 - 1)) * p6 ^ e6 < (sm * p6) * p6 ^ e6 := by
      have hpow : p6 ^ (e6 + 1) = p6 * p6 ^ e6 := pow_succ' p6 e6
      nlinarith
    have h4 : 2 * m * (p6 - 1) < sm * p6 := Nat.lt_of_mul_lt_mul_right h3
    have hp1 : p6 - 1 + 1 = p6 := by omega
    have h5 : 2 * m * p6 = 2 * m * (p6 - 1) + 2 * m := by nlinarith
    rw [Nat.mul_sub_right_distrib]
    omega
  -- Note 2*m - sm == 2 (mod 4), so either 2*m - sm = 2 or 6 <= 2*m - sm
  have hd_mod4 : (2 * m - sm) % 4 = 2 := by
    obtain ⟨k, hk⟩ := hm_odd
    obtain ⟨j, hj⟩ := h4sig
    omega
  set R := S - 2 * A + 1
  by_cases hp6R : p6 ≤ R
  · -- Standard bridging with p6 <= R and ratio <= 5 (6 * L <= R)
    set L := 2 * m - sm + 2 * A
    have h6LR : 6 * L ≤ R := by dsimp only [L, R]; omega
    have hRm : R < m := by dsimp only [R]; omega
    have hnot_dvd_m : ∀ d, ¬ (p6 * d ∣ m) := by
      intro d hdvd
      have hp6m : p6 ∣ m := dvd_trans (dvd_mul_right p6 d) hdvd
      exact hp6.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hp6m dvd_rfl)
    have exists_d : ∃ d, d ∣ m ∧ d < m ∧ L ≤ p6 * d ∧ p6 * d ≤ R := by
      by_cases hLp6 : L ≤ p6
      · exact ⟨1, one_dvd m, by omega, by simpa using hLp6, by simpa using hp6R⟩
      · have h1 : 1 ≤ R / p6 := Nat.div_pos hp6R hp6.pos
        have h2 : R / p6 ≤ m := (Nat.div_le_self R p6).trans hRm.le
        obtain ⟨d, hdm, hd1, hd2⟩ := hdense (R / p6) h1 h2
        have hleR : p6 * d ≤ R := by
          calc p6 * d ≤ p6 * (R / p6) := Nat.mul_le_mul_left p6 hd1
            _ ≤ R := Nat.mul_div_le R p6
        have hdm_lt : d < m := by
          by_contra! hge
          have : p6 * m ≤ R := le_trans (Nat.mul_le_mul_left p6 hge) hleR
          nlinarith
        have hgeL : L ≤ p6 * d := by
          have hdm_eq := Nat.div_add_mod R p6
          have hmlt := Nat.mod_lt R hp6.pos
          nlinarith
        exact ⟨d, hdm, hdm_lt, hgeL, hleR⟩
    obtain ⟨d, hdm, _, hgeL, hleR⟩ := exists_d
    set k := p6 * d
    have hkn : k ∣ n := by
      have hp6e : p6 ∣ p6 ^ e6 := dvd_pow_self p6 (by omega)
      have := Nat.mul_dvd_mul hdm hp6e
      simpa [n, k, Nat.mul_comm] using this
    have hklt : k < n := by
      have hmn : m < n := lt_mul_of_one_lt_right hm0 (one_lt_pow₀ hp6.one_lt (by omega))
      omega
    have hkne : k ≠ m := fun h => hnot_dvd_m d (h ▸ dvd_rfl)
    have hknotin : k ∉ m.properDivisors := fun hm => hnot_dvd_m d (Nat.mem_properDivisors.mp hm).1
    have hm_notin : m ∉ m.properDivisors := fun h => (Nat.mem_properDivisors.mp h).2.ne rfl
    have hS1_sub : insert m (insert k m.properDivisors) ⊆ n.properDivisors := by
      intro x hx
      simp only [mem_insert] at hx
      rcases hx with hx | hx | hx
      · rw [hx]
        exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right m _,
          lt_mul_of_one_lt_right hm0 (one_lt_pow₀ hp6.one_lt (by omega))⟩
      · rw [hx]; exact Nat.mem_properDivisors.mpr ⟨hkn, hklt⟩
      · exact hm_sub hx
    have hcov_AB : ∀ x, A ≤ x → x ≤ S - A → IsSubsetSum m.properDivisors x :=
      fun x hxA hxB => hcov_m x hxB (fun hm => by have := hMlt x hm; omega)
    have hcov_k := isSubsetSum_insert_extend hknotin hcov_AB (by omega : k ≤ (S - A) - A + 1) (by omega)
    have hm_notin' : m ∉ insert k m.properDivisors := by
      simp only [mem_insert, not_or]; exact ⟨hkne.symm, hm_notin⟩
    have hcov_km := isSubsetSum_insert_extend hm_notin' hcov_k (by omega : m ≤ (S - A + k) - A + 1) (by omega)
    have hdelta_ss : IsSubsetSum n.properDivisors delta := by
      by_cases hdA : delta < A
      · exact isSubsetSum_mono hm_sub (hcov_m delta (by omega) hdeltaM)
      · exact isSubsetSum_mono hS1_sub (hcov_km delta (by omega) (by omega))
    obtain ⟨T, hT, hTsum⟩ := hdelta_ss
    refine ⟨hn0, n.properDivisors \ T, sdiff_subset, ?_⟩
    have hdiff := Finset.sum_sdiff hT (f := fun d : ℕ => d)
    have hsn_pd := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    omega
  · -- Case p6 > R: must have 2*m - sm = 2 and e6 = 1, giving delta <= 4*A <= S - A directly!
    have hd2 : 2 * m - sm = 2 := by
      by_contra hne
      have hd6 : 6 ≤ 2 * m - sm := by omega
      have h1 : 6 * p6 < 2 * m := lt_of_le_of_lt (Nat.mul_le_mul_right p6 hd6) hd_p6_lt
      omega
    have he6_1 : e6 = 1 := by
      by_contra hne
      have he2 : 2 ≤ e6 := by omega
      have hprev_lt : ∑ d ∈ (m * p6 ^ (e6 - 1)).divisors, d < 2 * (m * p6 ^ (e6 - 1)) :=
        deficient_sum_divisors hdef_prev
      have hcop_prev : m.Coprime (p6 ^ (e6 - 1)) := hcop.pow_right (e6 - 1)
      have hsprev_eq : ∑ d ∈ (m * p6 ^ (e6 - 1)).divisors, d = sm * powerSum p6 (e6 - 1) := by
        rw [hcop_prev.sum_divisors_mul, powerSum_eq_sigma hp6]
      have hps_ge : p6 ^ (e6 - 1) + p6 ^ (e6 - 2) ≤ powerSum p6 (e6 - 1) := by
        cases h : e6 - 1 with
        | zero => omega
        | succ k =>
          have h1 : powerSum p6 (k + 1) = powerSum p6 k + p6 ^ (k + 1) := rfl
          have h2 : p6 ^ k ≤ powerSum p6 k := by
            cases k with
            | zero => simp [powerSum]
            | succ j => simp [powerSum]
          have h3 : e6 - 2 = k := by omega
          rw [h3]; omega
      have hpow_eq : p6 ^ (e6 - 1) = p6 * p6 ^ (e6 - 2) := by
        have : e6 - 1 = (e6 - 2) + 1 := by omega
        rw [this, pow_succ']
      rw [hsprev_eq] at hprev_lt
      have hge : sm * (p6 + 1) * p6 ^ (e6 - 2) < 2 * m * p6 * p6 ^ (e6 - 2) := by
        calc sm * (p6 + 1) * p6 ^ (e6 - 2)
            = sm * (p6 ^ (e6 - 1) + p6 ^ (e6 - 2)) := by rw [hpow_eq]; ring
          _ ≤ sm * powerSum p6 (e6 - 1) := Nat.mul_le_mul_left sm hps_ge
          _ < 2 * (m * p6 ^ (e6 - 1)) := hprev_lt
          _ = 2 * m * p6 * p6 ^ (e6 - 2) := by rw [hpow_eq]; ring
      have hlt2 : sm * (p6 + 1) < 2 * m * p6 := Nat.lt_of_mul_lt_mul_right hge
      have hsm_eq : 2 * m = sm + 2 := by omega
      have hexp1 : sm * (p6 + 1) = sm * p6 + sm := by ring
      have hexp2 : 2 * m * p6 = sm * p6 + 2 * p6 := by rw [hsm_eq]; ring
      have hlt3 : sm < 2 * p6 := by omega
      have hp6_lt : p6 < m := by
        have h1 : 2 * p6 < 2 * m := by
          have := hd_p6_lt
          rw [hd2] at this; exact this
        omega
      omega
    -- Now e6 = 1 and sm = 2*m - 2, so delta = sm * (p6 + 1) - 2*m*p6 = sm - 2*p6 <= 4*A <= S - A!
    have hdelta_small : delta ≤ S - A := by
      have hsn1 : sn = sm * (1 + p6) := by
        rw [hsn_eq, he6_1]; simp [powerSum]
      have hn1 : n = m * p6 := by dsimp only [n]; rw [he6_1, pow_one]
      have hsm_eq : 2 * m = sm + 2 := by omega
      have hdelta_eq : delta = sm - 2 * p6 := by
        have h1 : sn = sm + sm * p6 := by rw [hsn1]; ring
        have h2 : 2 * n = sm * p6 + 2 * p6 := by rw [hn1]; calc 2 * (m * p6) = (2 * m) * p6 := by ring
          _ = (sm + 2) * p6 := by rw [hsm_eq]
          _ = sm * p6 + 2 * p6 := by ring
        change sn - 2 * n = sm - 2 * p6
        rw [h1, h2]
        have h3 : sm + sm * p6 - (sm * p6 + 2 * p6) = sm - 2 * p6 := by
          rw [add_comm sm (sm * p6)]; exact Nat.add_sub_add_left (sm * p6) sm (2 * p6)
        exact h3
      have hp6_gt : S - 2 * A + 1 < p6 := by
        change ¬ p6 ≤ S - 2 * A + 1 at hp6R
        exact Nat.lt_of_not_ge hp6R
      rw [hdelta_eq]
      have hS_ge : 2 * A ≤ S := by linarith only [hS_eq, hsm_eq, hm15k, hA55]
      have hp6_2 : S + 2 ≤ 2 * A + p6 := by
        have h1 : S - 2 * A + 2 * A = S := Nat.sub_add_cancel hS_ge
        linarith only [hp6_gt, h1]
      have hsm_le : sm + A ≤ S + 2 * p6 := by linarith only [hS_eq, hsm_eq, hp6_2, hm15k, hA55]
      have hA_le_S : A ≤ S := by linarith only [hS_ge]
      have h1 : S - A + A = S := Nat.sub_add_cancel hA_le_S
      exact Nat.sub_le_of_le_add (by linarith only [hsm_le, h1])
    obtain ⟨T, hT, hTsum⟩ := isSubsetSum_mono hm_sub (hcov_m delta hdelta_small hdeltaM)
    refine ⟨hn0, n.properDivisors \ T, sdiff_subset, ?_⟩
    have hdiff := Finset.sum_sdiff hT (f := fun d : ℕ => d)
    have hsn_pd := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    have hsn_eq' : ∑ d ∈ n.divisors, d = sn := rfl
    have hdelta_def : delta = sn - 2 * n := rfl
    have h2n_le : 2 * n ≤ sn := hsn_gt.le
    have hT_le : ∑ d ∈ T, d ≤ ∑ d ∈ n.properDivisors, d := Finset.sum_le_sum_of_subset hT
    have h1 : sn - 2 * n + 2 * n = sn := Nat.sub_add_cancel h2n_le
    linarith only [hdiff, hTsum, hsn_pd, hsn_eq', hdelta_def, h1]

/- ### Section 4: The 19 verified base cases and their CRS certificates -/

private lemma base_525 : checkBaseDivList 525 12 7 18 [2, 14, 17] (divList3 3 1 5 2 7 1) = true := by decide +kernel
private lemma crs_21_5 : checkCRS 21 7 5 (divList3 3 1 7 1 1 0) = true := by decide +kernel
private lemma crs_15_7 : checkCRS 15 9 7 (divList3 3 1 5 1 1 0) = true := by decide +kernel

private lemma base_1155 : checkBaseDivList 1155 16 4 3 [2] (divList4 3 1 5 1 7 1 11 1) = true := by decide +kernel
private lemma crs_105_11 : checkCRS 105 13 11 (divList3 3 1 5 1 7 1) = true := by decide +kernel

private lemma base_1365 : checkBaseDivList 1365 16 5 3 [2] (divList4 3 1 5 1 7 1 13 1) = true := by decide +kernel
private lemma crs_105_13 : checkCRS 105 15 13 (divList3 3 1 5 1 7 1) = true := by decide +kernel

private lemma base_1785 : checkBaseDivList 1785 16 7 15 [2, 14] (divList4 3 1 5 1 7 1 17 1) = true := by decide +kernel
private lemma crs_105_17 : checkCRS 105 31 17 (divList3 3 1 5 1 7 1) = true := by decide +kernel

private lemma base_1995 : checkBaseDivList 1995 16 7 18 [2, 14, 17] (divList4 3 1 5 1 7 1 19 1) = true := by decide +kernel
private lemma crs_105_19 : checkCRS 105 36 19 (divList3 3 1 5 1 7 1) = true := by decide +kernel

private lemma base_2415 : checkBaseDivList 2415 16 7 18 [2, 14, 17] (divList4 3 1 5 1 7 1 23 1) = true := by decide +kernel
private lemma crs_105_23 : checkCRS 105 40 23 (divList3 3 1 5 1 7 1) = true := by decide +kernel

private lemma base_3045 : checkBaseDivList 3045 16 9 18 [2, 14, 17] (divList4 3 1 5 1 7 1 29 1) = true := by decide +kernel
private lemma crs_105_29 : checkCRS 105 46 29 (divList3 3 1 5 1 7 1) = true := by decide +kernel

private lemma base_3255 : checkBaseDivList 3255 16 9 18 [2, 14, 17] (divList4 3 1 5 1 7 1 31 1) = true := by decide +kernel
private lemma crs_105_31 : checkCRS 105 48 31 (divList3 3 1 5 1 7 1) = true := by decide +kernel

private lemma base_27195 : checkBaseDivList 27195 24 7 18 [2, 14, 17] (divList4 3 1 5 1 7 2 37 1) = true := by decide +kernel
private lemma crs_105_37 : checkCRS 105 54 37 (divList3 3 1 5 1 7 1) = true := by decide +kernel

private lemma base_4305 : checkBaseDivList 4305 16 9 18 [2, 14, 17] (divList4 3 1 5 1 7 1 41 1) = true := by decide +kernel
private lemma crs_105_41 : checkCRS 105 58 41 (divList3 3 1 5 1 7 1) = true := by decide +kernel

private lemma base_825 : checkBaseDivList 825 12 8 23 [2, 7, 10, 13, 22] (divList3 3 1 5 2 11 1) = true := by decide +kernel
private lemma crs_33_5 : checkCRS 33 12 5 (divList3 3 1 11 1 1 0) = true := by decide +kernel
private lemma crs_75_11 : checkCRS 75 24 11 (divList3 3 1 5 2 1 0) = true := by decide +kernel

private lemma base_2145 : checkBaseDivList 2145 16 7 11 [2, 7, 10] (divList4 3 1 5 1 11 1 13 1) = true := by decide +kernel
private lemma crs_195_11 : checkCRS 195 21 11 (divList3 3 1 5 1 13 1) = true := by decide +kernel
private lemma crs_165_13 : checkCRS 165 23 13 (divList3 3 1 5 1 11 1) = true := by decide +kernel

private lemma base_2805 : checkBaseDivList 2805 16 7 14 [2, 7, 10, 13] (divList4 3 1 5 1 11 1 17 1) = true := by decide +kernel
private lemma crs_255_11 : checkCRS 255 24 11 (divList3 3 1 5 1 17 1) = true := by decide +kernel
private lemma crs_165_17 : checkCRS 165 30 17 (divList3 3 1 5 1 11 1) = true := by decide +kernel

private lemma base_3135 : checkBaseDivList 3135 16 7 14 [2, 7, 10, 13] (divList4 3 1 5 1 11 1 19 1) = true := by decide +kernel
private lemma crs_285_11 : checkCRS 285 24 11 (divList3 3 1 5 1 19 1) = true := by decide +kernel
private lemma crs_165_19 : checkCRS 165 32 19 (divList3 3 1 5 1 11 1) = true := by decide +kernel

private lemma base_3315 : checkBaseDivList 3315 16 8 28 [2, 7, 10, 11, 12, 27] (divList4 3 1 5 1 13 1 17 1) = true := by decide +kernel
private lemma crs_255_13 : checkCRS 255 25 13 (divList3 3 1 5 1 17 1) = true := by decide +kernel
private lemma crs_195_17 : checkCRS 195 44 17 (divList3 3 1 5 1 13 1) = true := by decide +kernel

private lemma base_16575 : checkBaseDivList 16575 24 8 28 [2, 7, 10, 11, 12, 27] (divList4 3 1 5 2 13 1 17 1) = true := by decide +kernel
private lemma crs_663_5 : checkCRS 663 17 5 (divList3 3 1 13 1 17 1) = true := by decide +kernel

private lemma base_18525 : checkBaseDivList 18525 24 7 13 [2, 7, 10, 11, 12] (divList4 3 1 5 2 13 1 19 1) = true := by decide +kernel
private lemma crs_741_5 : checkCRS 741 17 5 (divList3 3 1 13 1 19 1) = true := by decide +kernel
private lemma crs_285_13 : checkCRS 285 25 13 (divList3 3 1 5 1 19 1) = true := by decide +kernel
private lemma crs_195_19 : checkCRS 195 68 19 (divList3 3 1 5 1 13 1) = true := by decide +kernel

private lemma base_22425 : checkBaseDivList 22425 24 9 51 [2, 7, 10, 11, 12, 35, 50] (divList4 3 1 5 2 13 1 23 1) = true := by decide +kernel
private lemma crs_897_5 : checkCRS 897 17 5 (divList3 3 1 13 1 23 1) = true := by decide +kernel
private lemma crs_345_13 : checkCRS 345 38 13 (divList3 3 1 5 1 23 1) = true := by decide +kernel
private lemma crs_195_23 : checkCRS 195 58 23 (divList3 3 1 5 1 13 1) = true := by decide +kernel

private lemma base_24225 : checkBaseDivList 24225 24 7 15 [2, 7, 10, 11, 12, 13, 14] (divList4 3 1 5 2 17 1 19 1) = true := by decide +kernel
private lemma crs_969_5 : checkCRS 969 17 5 (divList3 3 1 17 1 19 1) = true := by decide +kernel
private lemma crs_285_17 : checkCRS 285 81 17 (divList3 3 1 5 1 19 1) = true := by decide +kernel
private lemma crs_255_19 : checkCRS 255 69 19 (divList3 3 1 5 1 17 1) = true := by decide +kernel

/- ### Section 5: Computable checkers for d4 != 2 and for 3 not | sigma(n) -/

private def isPrimeNat (n : ℕ) : Bool :=
  if n < 2 then false
  else if n = 2 then true
  else if n % 2 = 0 then false
  else isPrimeAuxSafe n (n + 1) 3
where
  isPrimeAuxSafe (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
    if n < d * d then true
    else if n % d = 0 then false
    else isPrimeAuxSafe n fuel (d + 2)

private lemma isPrimeAuxSafe_true_of_prime {n fuel d : ℕ} (hn : n.Prime) (hd : 2 ≤ d) :
    isPrimeNat.isPrimeAuxSafe n fuel d = true := by
  induction fuel generalizing d with
  | zero => rfl
  | succ f ih =>
    simp only [isPrimeNat.isPrimeAuxSafe]
    by_cases hlt : n < d * d
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]
      have hne : n % d ≠ 0 := by
        intro h0
        have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero h0
        rcases hn.eq_one_or_self_of_dvd d hdvd with h1 | hself
        · omega
        · have : d * d ≤ n := by omega
          nlinarith
      simp only [hne, ↓reduceIte]
      exact ih (by omega)

private lemma isPrimeNat_true_of_prime {n : ℕ} (hn : n.Prime) : isPrimeNat n = true := by
  simp only [isPrimeNat]
  have h2 : ¬ n < 2 := by have := hn.two_le; omega
  simp only [h2, ↓reduceIte]
  by_cases hn2 : n = 2
  · simp [hn2]
  · simp only [hn2, ↓reduceIte]
    have hodd : n % 2 ≠ 0 := by
      intro h0
      have hdvd : 2 ∣ n := Nat.dvd_of_mod_eq_zero h0
      rcases hn.eq_one_or_self_of_dvd 2 hdvd with h1 | hself
      · omega
      · exact hn2 hself.symm
    simp only [hodd, ↓reduceIte]
    exact isPrimeAuxSafe_true_of_prime hn (by decide)

private def primes11To103 : List ℕ :=
  [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103]

private def primes11To2200 : List ℕ :=
  [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103,
   107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199,
   211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313,
   317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433,
   439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563,
   569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673,
   677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811,
   821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941,
   947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051,
   1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171,
   1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289,
   1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427,
   1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523,
   1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621,
   1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753,
   1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879,
   1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011,
   2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131,
   2137, 2141, 2143, 2153, 2161, 2179]

private def checkPrimeListComplete : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, cur, ps =>
    if isPrimeNat cur then
      match ps with
      | [] => false
      | p :: rest => decide (p = cur) && checkPrimeListComplete fuel (cur + 2) rest
    else
      checkPrimeListComplete fuel (cur + 2) ps

private lemma checkPrimeListComplete_sound {fuel cur : ℕ} {ps : List ℕ}
    (hodd : cur % 2 = 1) (hcur3 : 3 ≤ cur) (hchk : checkPrimeListComplete fuel cur ps = true) :
    ∀ p, p.Prime → cur ≤ p → p < cur + 2 * fuel → p ∈ ps := by
  induction fuel generalizing cur ps with
  | zero => intro p _ h1 h2; omega
  | succ f ih =>
    intro p hp h1 h2
    simp only [checkPrimeListComplete] at hchk
    by_cases hcur : isPrimeNat cur = true
    · simp only [hcur, ↓reduceIte] at hchk
      cases ps with
      | nil => simp at hchk
      | cons q rest =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
        by_cases hpcur : p = cur
        · rw [hpcur, ← hchk.1]; simp
        · have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
          exact List.mem_cons_of_mem q (ih (by omega) (by omega) hchk.2 p hp (by omega) (by omega))
    · simp only [hcur, Bool.false_eq_true, ↓reduceIte] at hchk
      have hpne : p ≠ cur := fun h => by
        subst h; exact hcur (isPrimeNat_true_of_prime hp)
      have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
      exact ih (by omega) (by omega) hchk p hp (by omega) (by omega)

private lemma primes11To103_complete_chk : checkPrimeListComplete 47 11 primes11To103 = true := by decide +kernel
private lemma primes11To103_sorted_chk : strictlySorted primes11To103 = true := by decide +kernel
private lemma primes11To2200_complete_chk : checkPrimeListComplete 1096 11 primes11To2200 = true := by decide +kernel
private lemma primes11To2200_sorted_chk : strictlySorted primes11To2200 = true := by decide +kernel

private lemma mem_primes11To103 {p : ℕ} (hp : p.Prime) (h1 : 11 ≤ p) (h2 : p ≤ 103) :
    p ∈ primes11To103 :=
  checkPrimeListComplete_sound (by decide) (by decide) primes11To103_complete_chk p hp h1 (by omega)

private lemma mem_primes11To2200 {p : ℕ} (hp : p.Prime) (h1 : 11 ≤ p) (h2 : p ≤ 2201) :
    p ∈ primes11To2200 :=
  checkPrimeListComplete_sound (by decide) (by decide) primes11To2200_complete_chk p hp h1 (by omega)

/- Checker 1: No c4 = 3 * 5^e2 * p3^e3 * p4^e4 < 10^7 with 3 not | sigma(c4) has 2*c4 = sigma(c4) + 2 -/
private def checkD4E4 (c3 s3 p4 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pw4, sp4 =>
    let c4 := c3 * pw4
    if 10 ^ 7 ≤ c4 then true
    else
      let s4 := s3 * sp4
      (decide (sp4 % 3 = 0) || decide (2 * c4 ≠ s4 + 2)) &&
        checkD4E4 c3 s3 p4 fuel (pw4 * p4) (1 + p4 * sp4)

private def checkD4E3 (c2 s2 p3 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pw3, sp3 =>
    let c3 := c2 * pw3
    if 10 ^ 7 ≤ c3 * 11 then true
    else
      let s3 := s2 * sp3
      (decide (sp3 % 3 = 0) ||
        primes11To103.all (fun p4 =>
          decide (p4 ≤ p3) || checkD4E4 c3 s3 p4 15 p4 (1 + p4))) &&
        checkD4E3 c2 s2 p3 fuel (pw3 * p3) (1 + p3 * sp3)

private def checkD4E2 (p3 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pw2, sp2 =>
    let c2 := 3 * pw2
    if 10 ^ 7 ≤ c2 * p3 * 11 then true
    else
      let s2 := 4 * sp2
      (decide (sp2 % 3 = 0) || checkD4E3 c2 s2 p3 15 p3 (1 + p3)) &&
        checkD4E2 p3 fuel (pw2 * 25) (1 + 5 * (1 + 5 * sp2))

private lemma checkD4E4_sound {c3 s3 p4 fuel e4 : ℕ}
    (hp4_pos : 1 ≤ p4) (he4 : 1 ≤ e4)
    (hchk : checkD4E4 c3 s3 p4 fuel (p4 ^ 1) (powerSum p4 1) = true)
    (hlt : c3 * p4 ^ e4 < 10 ^ 7) (hndiv : powerSum p4 e4 % 3 ≠ 0) :
    2 * (c3 * p4 ^ e4) ≠ s3 * powerSum p4 e4 + 2 := by
  have haux : ∀ fuel k, k ≤ e4 →
      checkD4E4 c3 s3 p4 fuel (p4 ^ k) (powerSum p4 k) = true →
      2 * (c3 * p4 ^ e4) ≠ s3 * powerSum p4 e4 + 2 := by
    intro fuel
    induction fuel with
    | zero => intro k _ h; simp [checkD4E4] at h
    | succ f ih =>
      intro k hke h
      simp only [checkD4E4] at h
      by_cases hbig : 10 ^ 7 ≤ c3 * p4 ^ k
      · exfalso
        have hpow : p4 ^ k ≤ p4 ^ e4 := Nat.pow_le_pow_right hp4_pos hke
        have : c3 * p4 ^ k ≤ c3 * p4 ^ e4 := Nat.mul_le_mul_left c3 hpow
        omega
      · simp only [hbig, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
        by_cases hkeq : k = e4
        · subst hkeq
          rcases h.1 with h0 | hne
          · exact absurd h0 hndiv
          · exact hne
        · have hnext : checkD4E4 c3 s3 p4 f (p4 ^ (k + 1)) (powerSum p4 (k + 1)) = true := by
            have h1 : p4 ^ k * p4 = p4 ^ (k + 1) := (pow_succ p4 k).symm
            have h2 : 1 + p4 * powerSum p4 k = powerSum p4 (k + 1) := (powerSum_succ_eq p4 k).symm
            rw [← h1, ← h2]; exact h.2
          exact ih (k + 1) (by omega) hnext
  exact haux fuel 1 he4 hchk

private lemma checkD4E3_sound {c2 s2 p3 p4 fuel e3 e4 : ℕ}
    (hp3 : p3.Prime) (hp4 : p4.Prime) (h34 : p3 < p4) (hp4_11 : 11 ≤ p4) (hp4_103 : p4 ≤ 103)
    (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hchk : checkD4E3 c2 s2 p3 fuel (p3 ^ 1) (powerSum p3 1) = true)
    (hlt : c2 * p3 ^ e3 * p4 ^ e4 < 10 ^ 7)
    (hndiv3 : powerSum p3 e3 % 3 ≠ 0) (hndiv4 : powerSum p4 e4 % 3 ≠ 0) :
    2 * (c2 * p3 ^ e3 * p4 ^ e4) ≠ s2 * powerSum p3 e3 * powerSum p4 e4 + 2 := by
  have haux : ∀ fuel k, k ≤ e3 →
      checkD4E3 c2 s2 p3 fuel (p3 ^ k) (powerSum p3 k) = true →
      2 * (c2 * p3 ^ e3 * p4 ^ e4) ≠ s2 * powerSum p3 e3 * powerSum p4 e4 + 2 := by
    intro fuel
    induction fuel with
    | zero => intro k _ h; simp [checkD4E3] at h
    | succ f ih =>
      intro k hke h
      simp only [checkD4E3] at h
      by_cases hbig : 10 ^ 7 ≤ c2 * p3 ^ k * 11
      · exfalso
        have hpow3 : p3 ^ k ≤ p3 ^ e3 := Nat.pow_le_pow_right hp3.pos hke
        have hpow4 : 11 ≤ p4 ^ e4 := le_trans hp4_11 (le_self_pow₀ hp4.pos (by omega))
        have : c2 * p3 ^ k * 11 ≤ c2 * p3 ^ e3 * p4 ^ e4 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left c2 hpow3) hpow4
        omega
      · simp only [hbig, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
          List.all_eq_true, decide_eq_true_eq] at h
        by_cases hkeq : k = e3
        · subst hkeq
          rcases h.1 with h0 | hall
          · exact absurd h0 hndiv3
          · have hmem := mem_primes11To103 hp4 hp4_11 hp4_103
            rcases hall p4 hmem with hle | h4chk
            · omega
            · have h4chk' : checkD4E4 (c2 * p3 ^ k) (s2 * powerSum p3 k) p4 15 (p4 ^ 1) (powerSum p4 1) = true := by
                have h1 : p4 ^ 1 = p4 := pow_one p4
                have h2 : powerSum p4 1 = 1 + p4 := by simp [powerSum]
                rw [h1, h2]; exact h4chk
              exact checkD4E4_sound hp4.pos he4 h4chk' hlt hndiv4
        · have hnext : checkD4E3 c2 s2 p3 f (p3 ^ (k + 1)) (powerSum p3 (k + 1)) = true := by
            have h1 : p3 ^ k * p3 = p3 ^ (k + 1) := (pow_succ p3 k).symm
            have h2 : 1 + p3 * powerSum p3 k = powerSum p3 (k + 1) := (powerSum_succ_eq p3 k).symm
            rw [← h1, ← h2]; exact h.2
          exact ih (k + 1) (by omega) hnext
  exact haux fuel 1 he3 hchk

private lemma powerSum_add2 (p k : ℕ) :
    powerSum p (k + 2) = 1 + p * (1 + p * powerSum p k) := by
  rw [powerSum_succ_eq, powerSum_succ_eq]

private lemma powerSum_5_mod3 (k : ℕ) :
    powerSum 5 k % 3 = if k % 2 = 0 then 1 else 0 := by
  induction k with
  | zero => decide
  | succ j ih =>
    rw [powerSum_succ_eq]
    by_cases hj : j % 2 = 0
    · simp only [hj, ↓reduceIte] at ih
      have hj1 : (j + 1) % 2 ≠ 0 := by omega
      simp only [hj1, ↓reduceIte]; omega
    · simp only [hj, ↓reduceIte] at ih
      have hj1 : (j + 1) % 2 = 0 := by omega
      simp only [hj1, ↓reduceIte]; omega

private lemma checkD4E2_sound {p3 p4 fuel e2 e3 e4 : ℕ}
    (hp3 : p3.Prime) (hp4 : p4.Prime) (h34 : p3 < p4) (hp4_11 : 11 ≤ p4) (hp4_103 : p4 ≤ 103)
    (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hchk : checkD4E2 p3 fuel 25 31 = true)
    (hlt : 3 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 < 10 ^ 7)
    (hndiv2 : powerSum 5 e2 % 3 ≠ 0)
    (hndiv3 : powerSum p3 e3 % 3 ≠ 0) (hndiv4 : powerSum p4 e4 % 3 ≠ 0) :
    2 * (3 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4) ≠
      4 * powerSum 5 e2 * powerSum p3 e3 * powerSum p4 e4 + 2 := by
  have he2_even : e2 % 2 = 0 := by
    have := powerSum_5_mod3 e2
    by_cases hev : e2 % 2 = 0
    · exact hev
    · simp [hev] at this; exact absurd this hndiv2
  have he2_ge2 : 2 ≤ e2 := by omega
  have haux : ∀ fuel k, 2 * k ≤ e2 →
      checkD4E2 p3 fuel (5 ^ (2 * k)) (powerSum 5 (2 * k)) = true →
      2 * (3 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4) ≠
        4 * powerSum 5 e2 * powerSum p3 e3 * powerSum p4 e4 + 2 := by
    intro fuel
    induction fuel with
    | zero => intro k _ h; simp [checkD4E2] at h
    | succ f ih =>
      intro k hke h
      simp only [checkD4E2] at h
      by_cases hbig : 10 ^ 7 ≤ 3 * 5 ^ (2 * k) * p3 * 11
      · exfalso
        have hpow2 : 5 ^ (2 * k) ≤ 5 ^ e2 := Nat.pow_le_pow_right (by decide) hke
        have hpow3 : p3 ≤ p3 ^ e3 := le_self_pow₀ hp3.pos (by omega)
        have hpow4 : 11 ≤ p4 ^ e4 := le_trans hp4_11 (le_self_pow₀ hp4.pos (by omega))
        have : 3 * 5 ^ (2 * k) * p3 * 11 ≤ 3 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 hpow2) hpow3) hpow4
        omega
      · simp only [hbig, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
        by_cases hkeq : 2 * k = e2
        · rw [hkeq] at h
          rcases h.1 with h0 | h3chk
          · exact absurd h0 hndiv2
          · have h3chk' : checkD4E3 (3 * 5 ^ e2) (4 * powerSum 5 e2) p3 15 (p3 ^ 1) (powerSum p3 1) = true := by
              have h1 : p3 ^ 1 = p3 := pow_one p3
              have h2 : powerSum p3 1 = 1 + p3 := by simp [powerSum]
              rw [h1, h2]; exact h3chk
            exact checkD4E3_sound hp3 hp4 h34 hp4_11 hp4_103 he3 he4 h3chk' hlt hndiv3 hndiv4
        · have hnext : checkD4E2 p3 f (5 ^ (2 * (k + 1))) (powerSum 5 (2 * (k + 1))) = true := by
            have h1 : 5 ^ (2 * k) * 25 = 5 ^ (2 * (k + 1)) := by
              rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; norm_num
            have h2 : 1 + 5 * (1 + 5 * powerSum 5 (2 * k)) = powerSum 5 (2 * (k + 1)) := by
              rw [show 2 * (k + 1) = 2 * k + 2 by omega, powerSum_add2]
            rw [← h1, ← h2]; exact h.2
          exact ih (k + 1) (by omega) hnext
  have h25 : 5 ^ (2 * 1) = 25 := by decide
  have h31 : powerSum 5 (2 * 1) = 31 := by decide
  exact haux fuel 1 (by omega) (by rw [h25, h31]; exact hchk)

private lemma d4_chk_7 : checkD4E2 7 10 25 31 = true := by decide +kernel
private lemma d4_chk_11 : checkD4E2 11 10 25 31 = true := by decide +kernel
private lemma d4_chk_13 : checkD4E2 13 10 25 31 = true := by decide +kernel
private lemma d4_chk_17 : checkD4E2 17 10 25 31 = true := by decide +kernel

private lemma d4_ge_six {n p3 p4 p5 p6 e2 e3 e4 e5 e6 : ℕ}
    (hn21 : n < 10 ^ 21) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h53 : 5 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hp3_cases : p3 = 7 ∨ p3 = 11 ∨ p3 = 13 ∨ p3 = 17) (hp4_103 : p4 ≤ 103)
    (hn : n = 3 ^ 1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6)
    (hdef_m : (3 ^ 1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5).Deficient)
    (hdef_c4 : (3 ^ 1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4).Deficient) :
    6 ≤ 2 * (3 ^ 1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4) -
      ∑ d ∈ (3 ^ 1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4).divisors, d := by
  set c4 := 3 ^ 1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4
  set s4 := ∑ d ∈ c4.divisors, d
  have hs4_eq : s4 = 4 * powerSum 5 e2 * powerSum p3 e3 * powerSum p4 e4 := by
    have h := sigma_eq_prod_four (by decide) (by decide) hp3 hp4 (by decide) h53 h34 (rfl : c4 = _)
    have h3 : powerSum 3 1 = 4 := by decide
    dsimp only [s4]; rw [h, h3]
  have hs4_lt : s4 < 2 * c4 := deficient_sum_divisors hdef_c4
  have hc4_odd : Odd c4 := by
    have h3 : Odd (3 ^ 1) := by decide
    have h5 : Odd (5 ^ e2) := Odd.pow (by decide)
    have h3' : Odd (p3 ^ e3) := Odd.pow (hp3.odd_of_ne_two (by omega))
    have h4' : Odd (p4 ^ e4) := Odd.pow (hp4.odd_of_ne_two (by omega))
    exact ((h3.mul h5).mul h3').mul h4'
  have h4s4 : 4 ∣ s4 := by
    rw [hs4_eq]; exact ⟨powerSum 5 e2 * powerSum p3 e3 * powerSum p4 e4, by ring⟩
  have hd_mod4 : (2 * c4 - s4) % 4 = 2 := by
    obtain ⟨k, hk⟩ := hc4_odd; obtain ⟨j, hj⟩ := h4s4; omega
  by_contra hlt6
  have hd2 : 2 * c4 = s4 + 2 := by omega
  -- If 3 ∣ s4 then 3 ∣ (2 * c4 - s4) = 2, contradiction!
  have h3c4 : 3 ∣ c4 := ⟨5 ^ e2 * p3 ^ e3 * p4 ^ e4, by dsimp only [c4]; ring⟩
  have h3ndiv : ¬ 3 ∣ s4 := by
    intro h3s4
    obtain ⟨a, ha⟩ := h3c4
    obtain ⟨b, hb⟩ := h3s4
    omega
  have hnd2 : powerSum 5 e2 % 3 ≠ 0 := fun h0 => h3ndiv (by
    rw [hs4_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (Nat.dvd_of_mod_eq_zero h0) 4) _) _)
  have hnd3 : powerSum p3 e3 % 3 ≠ 0 := fun h0 => h3ndiv (by
    rw [hs4_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _)
  have hnd4 : powerSum p4 e4 % 3 ≠ 0 := fun h0 => h3ndiv (by
    rw [hs4_eq]; exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _)
  -- Also from m = c4 * p5^e5 deficient and 2*c4 = s4 + 2, we get c4 <= p5 < p6, so c4^3 < n < 10^21 => c4 < 10^7!
  have hc4_lt_p5 : c4 ≤ p5 := by
    have hsm_lt : ∑ d ∈ (c4 * p5 ^ e5).divisors, d < 2 * (c4 * p5 ^ e5) :=
      deficient_sum_divisors hdef_m
    have hcop5 : c4.Coprime (p5 ^ e5) := by
      have hcop : ∀ a : ℕ, a.Prime → a < p5 → a.Coprime p5 := fun a ha hlt =>
        (ha.coprime_iff_not_dvd).mpr (fun hd => by have := (Nat.prime_dvd_prime_iff_eq ha hp5).mp hd; omega)
      exact ((((hcop 3 (by decide) (by omega)).pow _ _).mul_left
        ((hcop 5 (by decide) (by omega)).pow _ _)).mul_left
        ((hcop p3 hp3 (by omega)).pow _ _)).mul_left ((hcop p4 hp4 h45).pow _ _)
    rw [hcop5.sum_divisors_mul, ← powerSum_eq_sigma hp5] at hsm_lt
    have hps_ge : p5 ^ e5 + p5 ^ (e5 - 1) ≤ powerSum p5 e5 := by
      cases e5 with
      | zero => omega
      | succ j =>
        have h1 : powerSum p5 (j + 1) = powerSum p5 j + p5 ^ (j + 1) := rfl
        have h2 : p5 ^ j ≤ powerSum p5 j := by
          cases j with
          | zero => simp [powerSum]
          | succ r => simp only [powerSum]; omega
        have hsub : j + 1 - 1 = j := by omega
        rw [hsub]; omega
    have hpow : p5 ^ e5 = p5 * p5 ^ (e5 - 1) := by
      cases e5 with
      | zero => omega
      | succ j => simp [pow_succ']
    have h1 : s4 * (p5 + 1) * p5 ^ (e5 - 1) < 2 * c4 * p5 * p5 ^ (e5 - 1) := by
      calc s4 * (p5 + 1) * p5 ^ (e5 - 1)
          = s4 * (p5 ^ e5 + p5 ^ (e5 - 1)) := by rw [hpow]; ring
        _ ≤ s4 * powerSum p5 e5 := Nat.mul_le_mul_left s4 hps_ge
        _ < 2 * (c4 * p5 ^ e5) := hsm_lt
        _ = 2 * c4 * p5 * p5 ^ (e5 - 1) := by rw [hpow]; ring
    have h2 : s4 * (p5 + 1) < 2 * c4 * p5 := Nat.lt_of_mul_lt_mul_right h1
    have hexp1 : s4 * (p5 + 1) = s4 * p5 + s4 := by ring
    have hexp2 : 2 * c4 * p5 = s4 * p5 + 2 * p5 := by rw [hd2]; ring
    omega
  have hc4_lt : c4 < 10 ^ 7 := by
    have hp5e : p5 ≤ p5 ^ e5 := le_self_pow₀ hp5.pos (by omega)
    have hp6e : p6 ≤ p6 ^ e6 := le_self_pow₀ hp6.pos (by omega)
    have hcube : c4 * c4 * c4 < n := by
      have hn_eq : n = c4 * p5 ^ e5 * p6 ^ e6 := hn
      rw [hn_eq]
      have h1 : c4 * c4 ≤ c4 * p5 ^ e5 := Nat.mul_le_mul_left c4 (le_trans hc4_lt_p5 hp5e)
      have h2 : c4 < p6 ^ e6 := lt_of_lt_of_le (lt_of_le_of_lt hc4_lt_p5 h56) hp6e
      have hc4pos : 0 < c4 * c4 := by
        have : 0 < c4 := by
          dsimp only [c4]
          exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) _))
            (pow_pos hp3.pos _)) (pow_pos hp4.pos _)
        nlinarith
      exact lt_of_le_of_lt (Nat.mul_le_mul_right c4 h1) (Nat.mul_lt_mul_of_pos_left h2 (by nlinarith))
    by_contra! hge
    have : 10 ^ 21 ≤ c4 * c4 * c4 := by nlinarith
    omega
  have hc4_eq : c4 = 3 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 := by dsimp only [c4]; simp
  rw [hc4_eq] at hc4_lt hd2
  rw [hs4_eq] at hd2
  have hp4_11 : 11 ≤ p4 := next_prime_ge 8 11 hp4 (by
    rcases hp3_cases with rfl | rfl | rfl | rfl <;> omega) (by decide)
  rcases hp3_cases with rfl | rfl | rfl | rfl
  · exact checkD4E2_sound hp3 hp4 h34 hp4_11 hp4_103 he2 he3 he4 d4_chk_7 hc4_lt hnd2 hnd3 hnd4 hd2
  · exact checkD4E2_sound hp3 hp4 h34 hp4_11 hp4_103 he2 he3 he4 d4_chk_11 hc4_lt hnd2 hnd3 hnd4 hd2
  · exact checkD4E2_sound hp3 hp4 h34 hp4_11 hp4_103 he2 he3 he4 d4_chk_13 hc4_lt hnd2 hnd3 hnd4 hd2
  · exact checkD4E2_sound hp3 hp4 h34 hp4_11 hp4_103 he2 he3 he4 d4_chk_17 hc4_lt hnd2 hnd3 hnd4 hd2

/- Checker 2: Branch-and-bound for 3 not | sigma(n) -/
private def gcdOk (g : ℕ) (M : List ℕ) : Bool :=
  decide (3 ≤ g) && M.all (fun x => decide (x % g ≠ 0))

private def checkE6Loop (m sm q : ℕ) (M : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pw, sp =>
    if 10 ^ 21 ≤ m * pw then true
    else
      let nn := m * pw
      let sn := sm * sp
      if 2 * nn < sn then
        decide (sp % 3 = 0) || decide (sn - 2 * nn ∉ M)
      else
        checkE6Loop m sm q M fuel (pw * q) (1 + q * sp)

private def checkLeaf (m sm p5 : ℕ) (M : List ℕ) : Bool :=
  if sm * (p5 + 2) ≤ 2 * m * (p5 + 1) then true
  else
    let d := 2 * m - sm
    let ok1 := M.all (fun x =>
      if x < sm && (sm - x) % d = 0 then
        let q := (sm - x) / d
        decide (q ≤ p5) || decide (q % 3 ≠ 1) || decide (10 ^ 21 ≤ m * q) || !isPrimeNat q
      else true)
    let ok2 :=
      if sm % d = 0 then true
      else
        let q := sm / d + 1
        if p5 < q && m * q * q < 10 ^ 21 && isPrimeNat q then
          checkE6Loop m sm q M 25 (q * q) (1 + q + q * q)
        else true
    ok1 && ok2

private def checkE5Loop (c4 s4 p5 : ℕ) (M : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pw5, sp5 =>
    let m := c4 * pw5
    if 10 ^ 21 ≤ m * (p5 + 2) then true
    else
      let sm := s4 * sp5
      if 2 * m ≤ sm then true
      else
        (decide (sp5 % 3 = 0) || gcdOk (Nat.gcd sm (2 * m)) M || checkLeaf m sm p5 M) &&
          checkE5Loop c4 s4 p5 M fuel (pw5 * p5) (1 + p5 * sp5)

private def checkP5List (c4 s4 p4 : ℕ) (M : List ℕ) : List ℕ → Bool
  | [] =>
    decide (10 ^ 21 ≤ c4 * 2201 * 2203) ||
      decide (s4 * 2201 * 2203 ≤ 2 * c4 * 2200 * 2202)
  | p5 :: rest =>
    if p5 ≤ p4 then checkP5List c4 s4 p4 M rest
    else if 10 ^ 21 ≤ c4 * p5 * (p5 + 2) then true
    else if s4 * p5 * (p5 + 2) ≤ 2 * c4 * (p5 - 1) * (p5 + 1) then true
    else checkE5Loop c4 s4 p5 M 25 p5 (1 + p5) && checkP5List c4 s4 p4 M rest

private def checkE4Loop (c3 s3 p4 : ℕ) (M : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pw4, sp4 =>
    let c4 := c3 * pw4
    if 10 ^ 21 ≤ c4 * (p4 + 2) * (p4 + 4) then true
    else
      let s4 := s3 * sp4
      if 2 * c4 ≤ s4 then true
      else
        (decide (sp4 % 3 = 0) || gcdOk (Nat.gcd s4 (2 * c4)) M ||
          checkP5List c4 s4 p4 M primes11To2200) &&
          checkE4Loop c3 s3 p4 M fuel (pw4 * p4) (1 + p4 * sp4)

private def checkP4List (c3 s3 p3 : ℕ) (M : List ℕ) : List ℕ → Bool
  | [] => true
  | p4 :: rest =>
    if p4 ≤ p3 then checkP4List c3 s3 p3 M rest
    else if 10 ^ 21 ≤ c3 * p4 * (p4 + 2) * (p4 + 4) then true
    else if s3 * p4 * (p4 + 2) * (p4 + 4) ≤ 2 * c3 * (p4 - 1) * (p4 + 1) * (p4 + 3) then true
    else checkE4Loop c3 s3 p4 M 25 p4 (1 + p4) && checkP4List c3 s3 p3 M rest

private def checkE3Loop (c2 s2 p3 : ℕ) (M : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pw3, sp3 =>
    let c3 := c2 * pw3
    if 10 ^ 21 ≤ c3 * (p3 + 2) * (p3 + 4) * (p3 + 6) then true
    else
      let s3 := s2 * sp3
      (decide (sp3 % 3 = 0) || gcdOk (Nat.gcd s3 (2 * c3)) M ||
        checkP4List c3 s3 p3 M primes11To103) &&
        checkE3Loop c2 s2 p3 M fuel (pw3 * p3) (1 + p3 * sp3)

private def checkE2Loop (p3 : ℕ) (M : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pw2, sp2 =>
    let c2 := 3 * pw2
    if 10 ^ 21 ≤ c2 * p3 * (p3 + 2) * (p3 + 4) * (p3 + 6) then true
    else
      let s2 := 4 * sp2
      (decide (sp2 % 3 = 0) || gcdOk (Nat.gcd s2 (2 * c2)) M ||
        checkE3Loop c2 s2 p3 M 30 p3 (1 + p3)) &&
        checkE2Loop p3 M fuel (pw2 * 25) (1 + 5 * (1 + 5 * sp2))

private lemma gcdOk_sound {g sn n : ℕ} {M : List ℕ}
    (h1 : g ∣ sn) (h2 : g ∣ 2 * n) (hgt : 2 * n < sn)
    (hok : gcdOk g M = true) : sn - 2 * n ∉ M := by
  simp only [gcdOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  intro hmem
  have hnd : (sn - 2 * n) % g ≠ 0 := hok.2 _ hmem
  have hdvd : g ∣ sn - 2 * n := Nat.dvd_sub h1 h2
  exact hnd (Nat.mod_eq_zero_of_dvd hdvd)

private lemma checkE6Loop_sound {m sm q : ℕ} {M : List ℕ} {fuel e6 : ℕ}
    (hq : q.Prime) (he6 : 2 ≤ e6)
    (hchk : checkE6Loop m sm q M fuel (q ^ 2) (powerSum q 2) = true)
    (hn21 : m * q ^ e6 < 10 ^ 21)
    (hab : 2 * (m * q ^ e6) < sm * powerSum q e6)
    (hprev : sm * powerSum q (e6 - 1) < 2 * (m * q ^ (e6 - 1)))
    (hnd6 : powerSum q e6 % 3 ≠ 0) :
    sm * powerSum q e6 - 2 * (m * q ^ e6) ∉ M := by
  have haux : ∀ fuel k, 2 ≤ k → k ≤ e6 →
      checkE6Loop m sm q M fuel (q ^ k) (powerSum q k) = true →
      sm * powerSum q e6 - 2 * (m * q ^ e6) ∉ M := by
    intro fuel
    induction fuel with
    | zero => intro k _ _ h; simp [checkE6Loop] at h
    | succ f ih =>
      intro k hk2 hke h
      simp only [checkE6Loop] at h
      by_cases hbig : 10 ^ 21 ≤ m * q ^ k
      · exfalso
        have : m * q ^ k ≤ m * q ^ e6 := Nat.mul_le_mul_left m (Nat.pow_le_pow_right hq.pos hke)
        omega
      · simp only [hbig, ↓reduceIte] at h
        by_cases hgt : 2 * (m * q ^ k) < sm * powerSum q k
        · simp only [hgt, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at h
          have hkeq : k = e6 := by
            by_contra hne
            have hkle : k ≤ e6 - 1 := by omega
            have hmono := powerSum_ratio_mono hq.two_le hkle
            have h1 : 2 * (m * q ^ k) * q ^ (e6 - 1) < sm * powerSum q k * q ^ (e6 - 1) :=
              Nat.mul_lt_mul_of_pos_right hgt (pow_pos hq.pos _)
            have h2 : sm * (powerSum q k * q ^ (e6 - 1)) ≤ sm * (powerSum q (e6 - 1) * q ^ k) :=
              Nat.mul_le_mul_left sm hmono
            have h3 : sm * powerSum q (e6 - 1) * q ^ k < 2 * (m * q ^ (e6 - 1)) * q ^ k :=
              Nat.mul_lt_mul_of_pos_right hprev (pow_pos hq.pos _)
            linarith
          subst hkeq
          rcases h with h0 | hnotM
          · exact absurd h0 hnd6
          · exact hnotM
        · simp only [hgt, ↓reduceIte] at h
          have hne : k ≠ e6 := fun heq => by subst heq; exact hgt hab
          have hnext : checkE6Loop m sm q M f (q ^ (k + 1)) (powerSum q (k + 1)) = true := by
            have h1 : q ^ k * q = q ^ (k + 1) := (pow_succ q k).symm
            have h2 : 1 + q * powerSum q k = powerSum q (k + 1) := (powerSum_succ_eq q k).symm
            rw [← h1, ← h2]; exact h
          exact ih (k + 1) (by omega) (by omega) hnext
  exact haux fuel 2 le_rfl he6 hchk

private lemma checkLeaf_sound {m sm p5 p6 e6 : ℕ} {M : List ℕ}
    (hp6 : p6.Prime) (hp56 : p5 < p6) (hp5_ge3 : 3 ≤ p5) (hp5_odd : p5 % 2 = 1) (he6 : 1 ≤ e6)
    (hsm_lt : sm < 2 * m)
    (hn21 : m * p6 ^ e6 < 10 ^ 21)
    (hab : 2 * (m * p6 ^ e6) < sm * powerSum p6 e6)
    (hprev : sm * powerSum p6 (e6 - 1) < 2 * (m * p6 ^ (e6 - 1)))
    (hnd6 : powerSum p6 e6 % 3 ≠ 0)
    (hchk : checkLeaf m sm p5 M = true) :
    sm * powerSum p6 e6 - 2 * (m * p6 ^ e6) ∉ M := by
  have hp6_ge : p5 + 2 ≤ p6 := by
    have hp6_odd : p6 % 2 = 1 := hp6.eq_two_or_odd.resolve_left (by omega)
    omega
  have hsm_pos : 0 < sm := by
    by_contra! h0; have : sm = 0 := by omega
    subst this; simp at hab
  simp only [checkLeaf] at hchk
  by_cases hstop : sm * (p5 + 2) ≤ 2 * m * (p5 + 1)
  · exfalso
    have hps := powerSum_step_le_ceil (p := p6) (b := p5 + 2) (e := e6) (by omega) hp6_ge
    have h1 : 2 * (m * p6 ^ e6) * (p5 + 1) < sm * powerSum p6 e6 * (p5 + 1) :=
      Nat.mul_lt_mul_of_pos_right hab (by omega)
    have h2 : sm * (powerSum p6 e6 * (p5 + 1)) ≤ sm * ((p5 + 2) * p6 ^ e6) :=
      Nat.mul_le_mul_left sm (by simpa using hps)
    have h3 : (2 * m * (p5 + 1)) * p6 ^ e6 < (sm * (p5 + 2)) * p6 ^ e6 := by linarith
    have h4 := Nat.lt_of_mul_lt_mul_right h3
    omega
  · simp only [hstop, ↓reduceIte, Bool.and_eq_true] at hchk
    set d := 2 * m - sm
    have hd_pos : 0 < d := by omega
    by_cases he1 : e6 = 1
    · subst he1
      intro hmem
      have hps1 : powerSum p6 1 = 1 + p6 := by simp [powerSum]
      rw [hps1] at hnd6
      rw [hps1, pow_one] at hab hmem
      set x := sm * (1 + p6) - 2 * (m * p6)
      have hx_eq : sm - x = d * p6 := by
        have h1 : d * p6 = 2 * (m * p6) - sm * p6 := by
          dsimp only [d]; rw [Nat.mul_sub_right_distrib]; ring
        have h2 : sm * (1 + p6) = sm + sm * p6 := by ring
        omega
      have hx_lt : x < sm := by
        have : 0 < d * p6 := Nat.mul_pos hd_pos hp6.pos
        omega
      have hmod0 : (sm - x) % d = 0 := by rw [hx_eq]; exact Nat.mul_mod_right d p6
      have hdivq : (sm - x) / d = p6 := by
        rw [hx_eq, Nat.mul_div_cancel_left p6 hd_pos]
      have hok1 := (List.all_eq_true.mp hchk.1) x hmem
      simp only [hx_lt, hmod0, decide_true, and_self, ↓reduceIte, hdivq,
        Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hok1
      have hp6_mod3 : p6 % 3 = 1 := by
        have hne0 : p6 % 3 ≠ 0 := by
          intro h0
          have : 3 ∣ p6 := Nat.dvd_of_mod_eq_zero h0
          rcases hp6.eq_one_or_self_of_dvd 3 this with h1 | h3
          · omega
          · omega
        have hne2 : p6 % 3 ≠ 2 := by intro h2; omega
        omega
      have hp6_prime_b : isPrimeNat p6 = true := isPrimeNat_true_of_prime hp6
      have hn21' : m * p6 < 10 ^ 21 := by simpa using hn21
      rcases hok1 with ((h1 | h2) | h3) | h4
      · omega
      · exact h2 hp6_mod3
      · omega
      · rw [hp6_prime_b] at h4; exact Bool.noConfusion h4
    · have he2 : 2 ≤ e6 := by omega
      have hdp6_lt : d * p6 < 2 * m := by
        have hps := powerSum_mul_sub_lt hp6.two_le e6
        have h1 : 2 * (m * p6 ^ e6) * (p6 - 1) < sm * powerSum p6 e6 * (p6 - 1) :=
          Nat.mul_lt_mul_of_pos_right hab (by omega)
        have h2 : sm * (powerSum p6 e6 * (p6 - 1)) < sm * p6 ^ (e6 + 1) :=
          Nat.mul_lt_mul_of_pos_left hps hsm_pos
        have h3 : (2 * m * (p6 - 1)) * p6 ^ e6 < (sm * p6) * p6 ^ e6 := by
          rw [pow_succ'] at h2; nlinarith
        have h4 := Nat.lt_of_mul_lt_mul_right h3
        have hp1 : p6 - 1 + 1 = p6 := by omega
        have h5 : 2 * m * p6 = 2 * m * (p6 - 1) + 2 * m := by nlinarith
        dsimp only [d]; rw [Nat.mul_sub_right_distrib]; omega
      have hsm_lt_dp6 : sm < d * p6 := by
        have hps_ge : p6 ^ (e6 - 1) + p6 ^ (e6 - 2) ≤ powerSum p6 (e6 - 1) := by
          cases h : e6 - 1 with
          | zero => omega
          | succ k =>
            have h1 : powerSum p6 (k + 1) = powerSum p6 k + p6 ^ (k + 1) := rfl
            have h2 : p6 ^ k ≤ powerSum p6 k := by
              cases k with
              | zero => simp [powerSum]
              | succ j => simp only [powerSum]; omega
            have h3 : e6 - 2 = k := by omega
            rw [h3]; omega
        have hpow : p6 ^ (e6 - 1) = p6 * p6 ^ (e6 - 2) := by
          have : e6 - 1 = (e6 - 2) + 1 := by omega
          rw [this, pow_succ']
        have h1 : sm * (p6 + 1) * p6 ^ (e6 - 2) < 2 * m * p6 * p6 ^ (e6 - 2) := by
          calc sm * (p6 + 1) * p6 ^ (e6 - 2)
              = sm * (p6 ^ (e6 - 1) + p6 ^ (e6 - 2)) := by rw [hpow]; ring
            _ ≤ sm * powerSum p6 (e6 - 1) := Nat.mul_le_mul_left sm hps_ge
            _ < 2 * (m * p6 ^ (e6 - 1)) := hprev
            _ = 2 * m * p6 * p6 ^ (e6 - 2) := by rw [hpow]; ring
        have h2 := Nat.lt_of_mul_lt_mul_right h1
        have hexp : sm * (p6 + 1) = sm * p6 + sm := by ring
        dsimp only [d]; rw [Nat.mul_sub_right_distrib]; omega
      have hmod_ne : sm % d ≠ 0 := by
        intro h0
        have hdm := Nat.div_add_mod sm d
        have hsm_eq : d * (sm / d) = sm := by omega
        have h1 : d * (sm / d) < d * p6 := by omega
        have h2 : d * p6 < d * (sm / d + 1) := by
          have hexp : d * (sm / d + 1) = d * (sm / d) + d := by ring
          omega
        have hq1 := Nat.lt_of_mul_lt_mul_left h1
        have hq2 := Nat.lt_of_mul_lt_mul_left h2
        omega
      have hp6_eq : sm / d + 1 = p6 := by
        have hdm := Nat.div_add_mod sm d
        have hmlt := Nat.mod_lt sm hd_pos
        have h1 : d * (sm / d) < d * p6 := by omega
        have h2 : d * p6 < d * (sm / d + 2) := by
          have hexp : d * (sm / d + 2) = d * (sm / d) + 2 * d := by ring
          omega
        have h3 := Nat.lt_of_mul_lt_mul_left h1
        have h4 := Nat.lt_of_mul_lt_mul_left h2
        omega
      have hok2 := hchk.2
      simp only [hmod_ne, ↓reduceIte, hp6_eq] at hok2
      have hmq2 : m * p6 * p6 < 10 ^ 21 := by
        have : p6 * p6 ≤ p6 ^ e6 := by
          rw [← sq]; exact Nat.pow_le_pow_right hp6.pos he2
        have : m * (p6 * p6) ≤ m * p6 ^ e6 := Nat.mul_le_mul_left m this
        linarith
      have hcond : (decide (p5 < p6) = true ∧ decide (m * p6 * p6 < 10 ^ 21) = true) ∧
          isPrimeNat p6 = true :=
        ⟨⟨decide_eq_true hp56, decide_eq_true hmq2⟩, isPrimeNat_true_of_prime hp6⟩
      rw [if_pos hcond] at hok2
      have hchk' : checkE6Loop m sm p6 M 25 (p6 ^ 2) (powerSum p6 2) = true := by
        have h1 : p6 ^ 2 = p6 * p6 := sq p6
        have h2 : powerSum p6 2 = 1 + p6 + p6 * p6 := by simp [powerSum]; ring
        rw [h1, h2]; exact hok2
      exact checkE6Loop_sound hp6 he2 hchk' hn21 hab hprev hnd6

private lemma checkE5Loop_sound {c4 s4 p5 p6 e5 e6 : ℕ} {M : List ℕ} {fuel : ℕ}
    (hp5 : p5.Prime) (hp6 : p6.Prime) (hp5_ge3 : 3 ≤ p5) (hp56 : p5 < p6) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hdef5 : s4 * powerSum p5 e5 < 2 * (c4 * p5 ^ e5))
    (hn21 : c4 * p5 ^ e5 * p6 ^ e6 < 10 ^ 21)
    (hab : 2 * (c4 * p5 ^ e5 * p6 ^ e6) < s4 * powerSum p5 e5 * powerSum p6 e6)
    (hprev : s4 * powerSum p5 e5 * powerSum p6 (e6 - 1) < 2 * (c4 * p5 ^ e5 * p6 ^ (e6 - 1)))
    (hnd5 : powerSum p5 e5 % 3 ≠ 0) (hnd6 : powerSum p6 e6 % 3 ≠ 0)
    (hchk : checkE5Loop c4 s4 p5 M fuel (p5 ^ 1) (powerSum p5 1) = true) :
    s4 * powerSum p5 e5 * powerSum p6 e6 - 2 * (c4 * p5 ^ e5 * p6 ^ e6) ∉ M := by
  have hp5_odd : p5 % 2 = 1 := hp5.eq_two_or_odd.resolve_left (by omega)
  have hp6_ge : p5 + 2 ≤ p6 := by
    have hp6_odd : p6 % 2 = 1 := hp6.eq_two_or_odd.resolve_left (by omega)
    omega
  have haux : ∀ fuel k, 1 ≤ k → k ≤ e5 →
      checkE5Loop c4 s4 p5 M fuel (p5 ^ k) (powerSum p5 k) = true →
      s4 * powerSum p5 e5 * powerSum p6 e6 - 2 * (c4 * p5 ^ e5 * p6 ^ e6) ∉ M := by
    intro fuel
    induction fuel with
    | zero => intro k _ _ h; simp [checkE5Loop] at h
    | succ f ih =>
      intro k hk1 hke h
      simp only [checkE5Loop] at h
      by_cases hbig : 10 ^ 21 ≤ c4 * p5 ^ k * (p5 + 2)
      · exfalso
        have h1 : c4 * p5 ^ k ≤ c4 * p5 ^ e5 :=
          Nat.mul_le_mul_left c4 (Nat.pow_le_pow_right hp5.pos hke)
        have h2 : p5 + 2 ≤ p6 ^ e6 := le_trans hp6_ge (le_self_pow₀ hp6.pos (by omega))
        have := Nat.mul_le_mul h1 h2
        omega
      · simp only [hbig, ↓reduceIte] at h
        by_cases hab5 : 2 * (c4 * p5 ^ k) ≤ s4 * powerSum p5 k
        · exfalso
          have hmono := powerSum_ratio_mono hp5.two_le hke
          have h1 : 2 * (c4 * p5 ^ k) * p5 ^ e5 ≤ s4 * powerSum p5 k * p5 ^ e5 :=
            Nat.mul_le_mul_right _ hab5
          have h2 : s4 * (powerSum p5 k * p5 ^ e5) ≤ s4 * (powerSum p5 e5 * p5 ^ k) :=
            Nat.mul_le_mul_left s4 hmono
          have h3 : s4 * powerSum p5 e5 * p5 ^ k < 2 * (c4 * p5 ^ e5) * p5 ^ k :=
            Nat.mul_lt_mul_of_pos_right hdef5 (pow_pos hp5.pos _)
          linarith
        · simp only [hab5, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
          by_cases hkeq : k = e5
          · subst hkeq
            rcases h.1 with (h0 | hgcd) | hleaf
            · exact absurd h0 hnd5
            · exact gcdOk_sound
                (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)
                (by
                  have h1 : Nat.gcd (s4 * powerSum p5 k) (2 * (c4 * p5 ^ k)) ∣ 2 * (c4 * p5 ^ k) :=
                    Nat.gcd_dvd_right _ _
                  have heq : 2 * (c4 * p5 ^ k * p6 ^ e6) = 2 * (c4 * p5 ^ k) * p6 ^ e6 := by ring
                  rw [heq]; exact dvd_mul_of_dvd_left h1 _)
                hab hgcd
            · exact checkLeaf_sound hp6 hp56 hp5_ge3 hp5_odd he6 hdef5 hn21 hab hprev hnd6 hleaf
          · have hnext : checkE5Loop c4 s4 p5 M f (p5 ^ (k + 1)) (powerSum p5 (k + 1)) = true := by
              have h1 : p5 ^ k * p5 = p5 ^ (k + 1) := (pow_succ p5 k).symm
              have h2 : 1 + p5 * powerSum p5 k = powerSum p5 (k + 1) := (powerSum_succ_eq p5 k).symm
              rw [← h1, ← h2]; exact h.2
            exact ih (k + 1) (by omega) (by omega) hnext
  exact haux fuel 1 le_rfl he5 hchk

private lemma step_abundant_two {c4 s4 p5 p6 e5 e6 b : ℕ}
    (hp5 : p5.Prime) (hp6 : p6.Prime) (h56 : p5 < p6) (hb3 : 3 ≤ b) (hbp5 : b ≤ p5)
    (hab : 2 * (c4 * p5 ^ e5 * p6 ^ e6) < s4 * powerSum p5 e5 * powerSum p6 e6) :
    2 * c4 * (b - 1) * (b + 1) < s4 * b * (b + 2) := by
  have hp5_odd : p5 % 2 = 1 := hp5.eq_two_or_odd.resolve_left (by omega)
  have hp6_odd : p6 % 2 = 1 := hp6.eq_two_or_odd.resolve_left (by omega)
  have hbp6 : b + 2 ≤ p6 := by omega
  have hc5 := powerSum_step_le_ceil (by omega : 2 ≤ b) hbp5 (e := e5)
  have hc6 := powerSum_step_le_ceil (by omega : 2 ≤ b + 2) hbp6 (e := e6)
  have hD : 0 < (b - 1) * (b + 1) := Nat.mul_pos (by omega) (by omega)
  have h1 : 2 * (c4 * p5 ^ e5 * p6 ^ e6) * ((b - 1) * (b + 1)) <
      (s4 * powerSum p5 e5 * powerSum p6 e6) * ((b - 1) * (b + 1)) :=
    Nat.mul_lt_mul_of_pos_right hab hD
  have h2 : (s4 * powerSum p5 e5 * powerSum p6 e6) * ((b - 1) * (b + 1)) ≤
      (s4 * b * (b + 2)) * (p5 ^ e5 * p6 ^ e6) := by
    have hL : (s4 * powerSum p5 e5 * powerSum p6 e6) * ((b - 1) * (b + 1)) =
        s4 * (powerSum p5 e5 * (b - 1)) * (powerSum p6 e6 * (b + 1)) := by ring
    have hR : (s4 * b * (b + 2)) * (p5 ^ e5 * p6 ^ e6) =
        s4 * (b * p5 ^ e5) * ((b + 2) * p6 ^ e6) := by ring
    rw [hL, hR]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left s4 hc5) (by simpa using hc6)
  have h3 : (2 * c4 * (b - 1) * (b + 1)) * (p5 ^ e5 * p6 ^ e6) <
      (s4 * b * (b + 2)) * (p5 ^ e5 * p6 ^ e6) := by linarith
  exact Nat.lt_of_mul_lt_mul_right h3

private lemma checkP5List_sound {c4 s4 p4 p5 p6 e5 e6 : ℕ} {M : List ℕ}
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime) (h45 : p4 < p5) (h56 : p5 < p6)
    (hp5_11 : 11 ≤ p5) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hdef5 : s4 * powerSum p5 e5 < 2 * (c4 * p5 ^ e5))
    (hn21 : c4 * p5 ^ e5 * p6 ^ e6 < 10 ^ 21)
    (hab : 2 * (c4 * p5 ^ e5 * p6 ^ e6) < s4 * powerSum p5 e5 * powerSum p6 e6)
    (hprev : s4 * powerSum p5 e5 * powerSum p6 (e6 - 1) < 2 * (c4 * p5 ^ e5 * p6 ^ (e6 - 1)))
    (hnd5 : powerSum p5 e5 % 3 ≠ 0) (hnd6 : powerSum p6 e6 % 3 ≠ 0)
    (hchk : checkP5List c4 s4 p4 M primes11To2200 = true) :
    s4 * powerSum p5 e5 * powerSum p6 e6 - 2 * (c4 * p5 ^ e5 * p6 ^ e6) ∉ M := by
  have hp5_odd : p5 % 2 = 1 := hp5.eq_two_or_odd.resolve_left (by omega)
  have hp6_odd : p6 % 2 = 1 := hp6.eq_two_or_odd.resolve_left (by omega)
  have haux : ∀ ps : List ℕ, ps.Pairwise (· < ·) →
      (p5 ≤ 2201 → p5 ∈ ps) → (∀ q ∈ ps, 3 ≤ q) → (∀ q ∈ ps, q ≤ 2201) →
      checkP5List c4 s4 p4 M ps = true →
      s4 * powerSum p5 e5 * powerSum p6 e6 - 2 * (c4 * p5 ^ e5 * p6 ^ e6) ∉ M := by
    intro ps
    induction ps with
    | nil =>
      intro _ hmem _ _ h
      have hp5_big : 2201 < p5 := by
        by_contra! hle
        exact absurd (hmem hle) (by simp)
      simp only [checkP5List, Bool.or_eq_true, decide_eq_true_eq] at h
      exfalso
      rcases h with h1 | h2
      · have h5e : 2201 ≤ p5 ^ e5 := le_trans (by omega) (le_self_pow₀ hp5.pos (by omega))
        have h6e : 2203 ≤ p6 ^ e6 := le_trans (by omega) (le_self_pow₀ hp6.pos (by omega))
        have := Nat.mul_le_mul (Nat.mul_le_mul_left c4 h5e) h6e
        omega
      · have hbd := step_abundant_two hp5 hp6 h56 (by decide : 3 ≤ 2201) (by omega) hab
        omega
    | cons q rest ih =>
      intro hpw hmem hge3 hle2201 h
      simp only [checkP5List] at h
      have hq3 : 3 ≤ q := hge3 q (by simp)
      have hq2201 : q ≤ 2201 := hle2201 q (by simp)
      by_cases hqp4 : q ≤ p4
      · simp only [hqp4, ↓reduceIte] at h
        refine ih (List.pairwise_cons.mp hpw).2 ?_ (fun x hx => hge3 x (by simp [hx]))
          (fun x hx => hle2201 x (by simp [hx])) h
        intro hle
        rcases List.mem_cons.mp (hmem hle) with rfl | hr
        · omega
        · exact hr
      · simp only [hqp4, ↓reduceIte] at h
        by_cases hqp5 : p5 < q
        · exfalso
          have hle_p5 : p5 ≤ 2201 := by omega
          rcases List.mem_cons.mp (hmem hle_p5) with rfl | hr
          · omega
          · have := (List.pairwise_cons.mp hpw).1 p5 hr
            omega
        · by_cases hbig : 10 ^ 21 ≤ c4 * q * (q + 2)
          · exfalso
            have h5e : q ≤ p5 ^ e5 := le_trans (by omega) (le_self_pow₀ hp5.pos (by omega))
            have h6e : q + 2 ≤ p6 ^ e6 := le_trans (by omega) (le_self_pow₀ hp6.pos (by omega))
            have := Nat.mul_le_mul (Nat.mul_le_mul_left c4 h5e) h6e
            omega
          · simp only [hbig, ↓reduceIte] at h
            by_cases hstop : s4 * q * (q + 2) ≤ 2 * c4 * (q - 1) * (q + 1)
            · exfalso
              have hbd := step_abundant_two hp5 hp6 h56 hq3 (by omega) hab
              omega
            · simp only [hstop, ↓reduceIte, Bool.and_eq_true] at h
              by_cases hqeq : q = p5
              · subst hqeq
                have h5chk' : checkE5Loop c4 s4 q M 25 (q ^ 1) (powerSum q 1) = true := by
                  have h1 : q ^ 1 = q := pow_one q
                  have h2 : powerSum q 1 = 1 + q := by simp [powerSum]
                  rw [h1, h2]; exact h.1
                exact checkE5Loop_sound hp5 hp6 hq3 h56 he5 he6 hdef5 hn21 hab hprev hnd5 hnd6 h5chk'
              · refine ih (List.pairwise_cons.mp hpw).2 ?_ (fun x hx => hge3 x (by simp [hx]))
                  (fun x hx => hle2201 x (by simp [hx])) h.2
                intro hle
                rcases List.mem_cons.mp (hmem hle) with rfl | hr
                · exact absurd rfl hqeq
                · exact hr
  have hge3 : ∀ q ∈ primes11To2200, 3 ≤ q := by
    have : primes11To2200.all (fun q => decide (3 ≤ q)) = true := by decide +kernel
    exact fun q hq => of_decide_eq_true (List.all_eq_true.mp this q hq)
  have hle2201 : ∀ q ∈ primes11To2200, q ≤ 2201 := by
    have : primes11To2200.all (fun q => decide (q ≤ 2201)) = true := by decide +kernel
    exact fun q hq => of_decide_eq_true (List.all_eq_true.mp this q hq)
  exact haux primes11To2200 (strictlySorted_pairwise primes11To2200_sorted_chk)
    (fun hle => mem_primes11To2200 hp5 hp5_11 hle) hge3 hle2201 hchk

private lemma checkE4Loop_sound {c3 s3 p4 p5 p6 e4 e5 e6 : ℕ} {M : List ℕ} {fuel : ℕ}
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime) (hp4_ge3 : 3 ≤ p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hp5_11 : 11 ≤ p5) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hdef4 : s3 * powerSum p4 e4 < 2 * (c3 * p4 ^ e4))
    (hdef5 : s3 * powerSum p4 e4 * powerSum p5 e5 < 2 * (c3 * p4 ^ e4 * p5 ^ e5))
    (hn21 : c3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 < 10 ^ 21)
    (hab : 2 * (c3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) < s3 * powerSum p4 e4 * powerSum p5 e5 * powerSum p6 e6)
    (hprev : s3 * powerSum p4 e4 * powerSum p5 e5 * powerSum p6 (e6 - 1) <
      2 * (c3 * p4 ^ e4 * p5 ^ e5 * p6 ^ (e6 - 1)))
    (hnd4 : powerSum p4 e4 % 3 ≠ 0) (hnd5 : powerSum p5 e5 % 3 ≠ 0) (hnd6 : powerSum p6 e6 % 3 ≠ 0)
    (hchk : checkE4Loop c3 s3 p4 M fuel (p4 ^ 1) (powerSum p4 1) = true) :
    s3 * powerSum p4 e4 * powerSum p5 e5 * powerSum p6 e6 -
      2 * (c3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) ∉ M := by
  have hp4_odd : p4 % 2 = 1 := hp4.eq_two_or_odd.resolve_left (by omega)
  have hp5_odd : p5 % 2 = 1 := hp5.eq_two_or_odd.resolve_left (by omega)
  have hp6_odd : p6 % 2 = 1 := hp6.eq_two_or_odd.resolve_left (by omega)
  have haux : ∀ fuel k, 1 ≤ k → k ≤ e4 →
      checkE4Loop c3 s3 p4 M fuel (p4 ^ k) (powerSum p4 k) = true →
      s3 * powerSum p4 e4 * powerSum p5 e5 * powerSum p6 e6 -
        2 * (c3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) ∉ M := by
    intro fuel
    induction fuel with
    | zero => intro k _ _ h; simp [checkE4Loop] at h
    | succ f ih =>
      intro k hk1 hke h
      simp only [checkE4Loop] at h
      by_cases hbig : 10 ^ 21 ≤ c3 * p4 ^ k * (p4 + 2) * (p4 + 4)
      · exfalso
        have h1 : c3 * p4 ^ k ≤ c3 * p4 ^ e4 :=
          Nat.mul_le_mul_left c3 (Nat.pow_le_pow_right hp4.pos hke)
        have h2 : p4 + 2 ≤ p5 ^ e5 := le_trans (by omega) (le_self_pow₀ hp5.pos (by omega))
        have h3 : p4 + 4 ≤ p6 ^ e6 := le_trans (by omega) (le_self_pow₀ hp6.pos (by omega))
        have := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
        omega
      · simp only [hbig, ↓reduceIte] at h
        by_cases hab4 : 2 * (c3 * p4 ^ k) ≤ s3 * powerSum p4 k
        · exfalso
          have hmono := powerSum_ratio_mono hp4.two_le hke
          have h1 : 2 * (c3 * p4 ^ k) * p4 ^ e4 ≤ s3 * powerSum p4 k * p4 ^ e4 :=
            Nat.mul_le_mul_right _ hab4
          have h2 : s3 * (powerSum p4 k * p4 ^ e4) ≤ s3 * (powerSum p4 e4 * p4 ^ k) :=
            Nat.mul_le_mul_left s3 hmono
          have h3 : s3 * powerSum p4 e4 * p4 ^ k < 2 * (c3 * p4 ^ e4) * p4 ^ k :=
            Nat.mul_lt_mul_of_pos_right hdef4 (pow_pos hp4.pos _)
          linarith
        · simp only [hab4, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
          by_cases hkeq : k = e4
          · subst hkeq
            rcases h.1 with (h0 | hgcd) | hp5chk
            · exact absurd h0 hnd4
            · exact gcdOk_sound
                (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _) _)
                (by
                  have h1 : Nat.gcd (s3 * powerSum p4 k) (2 * (c3 * p4 ^ k)) ∣ 2 * (c3 * p4 ^ k) :=
                    Nat.gcd_dvd_right _ _
                  have heq : 2 * (c3 * p4 ^ k * p5 ^ e5 * p6 ^ e6) =
                      2 * (c3 * p4 ^ k) * (p5 ^ e5 * p6 ^ e6) := by ring
                  rw [heq]; exact dvd_mul_of_dvd_left h1 _)
                hab hgcd
            · exact checkP5List_sound hp4 hp5 hp6 h45 h56 hp5_11 he5 he6 hdef5 hn21 hab hprev hnd5 hnd6 hp5chk
          · have hnext : checkE4Loop c3 s3 p4 M f (p4 ^ (k + 1)) (powerSum p4 (k + 1)) = true := by
              have h1 : p4 ^ k * p4 = p4 ^ (k + 1) := (pow_succ p4 k).symm
              have h2 : 1 + p4 * powerSum p4 k = powerSum p4 (k + 1) := (powerSum_succ_eq p4 k).symm
              rw [← h1, ← h2]; exact h.2
            exact ih (k + 1) (by omega) (by omega) hnext
  exact haux fuel 1 le_rfl he4 hchk

private lemma step_abundant_three {c3 s3 p4 p5 p6 e4 e5 e6 b : ℕ}
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime) (h45 : p4 < p5) (h56 : p5 < p6)
    (hb3 : 3 ≤ b) (hbp4 : b ≤ p4)
    (hab : 2 * (c3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) < s3 * powerSum p4 e4 * powerSum p5 e5 * powerSum p6 e6) :
    2 * c3 * (b - 1) * (b + 1) * (b + 3) < s3 * b * (b + 2) * (b + 4) := by
  have hp4_odd : p4 % 2 = 1 := hp4.eq_two_or_odd.resolve_left (by omega)
  have hp5_odd : p5 % 2 = 1 := hp5.eq_two_or_odd.resolve_left (by omega)
  have hp6_odd : p6 % 2 = 1 := hp6.eq_two_or_odd.resolve_left (by omega)
  have hbp5 : b + 2 ≤ p5 := by omega
  have hbp6 : b + 4 ≤ p6 := by omega
  have hc4 := powerSum_step_le_ceil (by omega : 2 ≤ b) hbp4 (e := e4)
  have hc5 := powerSum_step_le_ceil (by omega : 2 ≤ b + 2) hbp5 (e := e5)
  have hc6 := powerSum_step_le_ceil (by omega : 2 ≤ b + 4) hbp6 (e := e6)
  have hD : 0 < (b - 1) * (b + 1) * (b + 3) := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have h1 : 2 * (c3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) * ((b - 1) * (b + 1) * (b + 3)) <
      (s3 * powerSum p4 e4 * powerSum p5 e5 * powerSum p6 e6) * ((b - 1) * (b + 1) * (b + 3)) :=
    Nat.mul_lt_mul_of_pos_right hab hD
  have h2 : (s3 * powerSum p4 e4 * powerSum p5 e5 * powerSum p6 e6) * ((b - 1) * (b + 1) * (b + 3)) ≤
      (s3 * b * (b + 2) * (b + 4)) * (p4 ^ e4 * p5 ^ e5 * p6 ^ e6) := by
    have hL : (s3 * powerSum p4 e4 * powerSum p5 e5 * powerSum p6 e6) * ((b - 1) * (b + 1) * (b + 3)) =
        s3 * (powerSum p4 e4 * (b - 1)) * (powerSum p5 e5 * (b + 1)) * (powerSum p6 e6 * (b + 3)) := by ring
    have hR : (s3 * b * (b + 2) * (b + 4)) * (p4 ^ e4 * p5 ^ e5 * p6 ^ e6) =
        s3 * (b * p4 ^ e4) * ((b + 2) * p5 ^ e5) * ((b + 4) * p6 ^ e6) := by ring
    rw [hL, hR]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left s3 hc4) (by simpa using hc5)) (by simpa using hc6)
  have h3 : (2 * c3 * (b - 1) * (b + 1) * (b + 3)) * (p4 ^ e4 * p5 ^ e5 * p6 ^ e6) <
      (s3 * b * (b + 2) * (b + 4)) * (p4 ^ e4 * p5 ^ e5 * p6 ^ e6) := by linarith
  exact Nat.lt_of_mul_lt_mul_right h3

private lemma checkP4List_sound {c3 s3 p3 p4 p5 p6 e4 e5 e6 : ℕ} {M : List ℕ}
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hp4_11 : 11 ≤ p4) (hp4_103 : p4 ≤ 103) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hdef4 : s3 * powerSum p4 e4 < 2 * (c3 * p4 ^ e4))
    (hdef5 : s3 * powerSum p4 e4 * powerSum p5 e5 < 2 * (c3 * p4 ^ e4 * p5 ^ e5))
    (hn21 : c3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 < 10 ^ 21)
    (hab : 2 * (c3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) < s3 * powerSum p4 e4 * powerSum p5 e5 * powerSum p6 e6)
    (hprev : s3 * powerSum p4 e4 * powerSum p5 e5 * powerSum p6 (e6 - 1) <
      2 * (c3 * p4 ^ e4 * p5 ^ e5 * p6 ^ (e6 - 1)))
    (hnd4 : powerSum p4 e4 % 3 ≠ 0) (hnd5 : powerSum p5 e5 % 3 ≠ 0) (hnd6 : powerSum p6 e6 % 3 ≠ 0)
    (hchk : checkP4List c3 s3 p3 M primes11To103 = true) :
    s3 * powerSum p4 e4 * powerSum p5 e5 * powerSum p6 e6 -
      2 * (c3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) ∉ M := by
  have hp4_odd : p4 % 2 = 1 := hp4.eq_two_or_odd.resolve_left (by omega)
  have hp5_odd : p5 % 2 = 1 := hp5.eq_two_or_odd.resolve_left (by omega)
  have hp6_odd : p6 % 2 = 1 := hp6.eq_two_or_odd.resolve_left (by omega)
  have haux : ∀ ps : List ℕ, ps.Pairwise (· < ·) → p4 ∈ ps → (∀ q ∈ ps, 3 ≤ q) →
      checkP4List c3 s3 p3 M ps = true →
      s3 * powerSum p4 e4 * powerSum p5 e5 * powerSum p6 e6 -
        2 * (c3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) ∉ M := by
    intro ps
    induction ps with
    | nil => intro _ hmem; simp at hmem
    | cons q rest ih =>
      intro hpw hmem hge3 h
      simp only [checkP4List] at h
      have hq3 : 3 ≤ q := hge3 q (by simp)
      by_cases hqp3 : q ≤ p3
      · simp only [hqp3, ↓reduceIte] at h
        rcases List.mem_cons.mp hmem with rfl | hr
        · omega
        · exact ih (List.pairwise_cons.mp hpw).2 hr (fun x hx => hge3 x (by simp [hx])) h
      · simp only [hqp3, ↓reduceIte] at h
        have hqle4 : q ≤ p4 := by
          rcases List.mem_cons.mp hmem with rfl | hr
          · exact le_rfl
          · exact ((List.pairwise_cons.mp hpw).1 p4 hr).le
        by_cases hbig : 10 ^ 21 ≤ c3 * q * (q + 2) * (q + 4)
        · exfalso
          have h4e : q ≤ p4 ^ e4 := le_trans hqle4 (le_self_pow₀ hp4.pos (by omega))
          have h5e : q + 2 ≤ p5 ^ e5 := le_trans (by omega) (le_self_pow₀ hp5.pos (by omega))
          have h6e : q + 4 ≤ p6 ^ e6 := le_trans (by omega) (le_self_pow₀ hp6.pos (by omega))
          have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left c3 h4e) h5e) h6e
          omega
        · simp only [hbig, ↓reduceIte] at h
          by_cases hstop : s3 * q * (q + 2) * (q + 4) ≤ 2 * c3 * (q - 1) * (q + 1) * (q + 3)
          · exfalso
            have hbd := step_abundant_three hp4 hp5 hp6 h45 h56 hq3 hqle4 hab
            omega
          · simp only [hstop, ↓reduceIte, Bool.and_eq_true] at h
            rcases List.mem_cons.mp hmem with rfl | hr
            · have h4chk' : checkE4Loop c3 s3 p4 M 25 (p4 ^ 1) (powerSum p4 1) = true := by
                have h1 : p4 ^ 1 = p4 := pow_one p4
                have h2 : powerSum p4 1 = 1 + p4 := by simp [powerSum]
                rw [h1, h2]; exact h.1
              exact checkE4Loop_sound hp4 hp5 hp6 hq3 h45 h56 (by omega) he4 he5 he6 hdef4 hdef5
                hn21 hab hprev hnd4 hnd5 hnd6 h4chk'
            · exact ih (List.pairwise_cons.mp hpw).2 hr (fun x hx => hge3 x (by simp [hx])) h.2
  have hge3 : ∀ q ∈ primes11To103, 3 ≤ q := by
    have : primes11To103.all (fun q => decide (3 ≤ q)) = true := by decide +kernel
    exact fun q hq => of_decide_eq_true (List.all_eq_true.mp this q hq)
  exact haux primes11To103 (strictlySorted_pairwise primes11To103_sorted_chk)
    (mem_primes11To103 hp4 hp4_11 hp4_103) hge3 hchk

private lemma checkE3Loop_sound {c2 s2 p3 p4 p5 p6 e3 e4 e5 e6 : ℕ} {M : List ℕ} {fuel : ℕ}
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h53 : 5 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hp4_11 : 11 ≤ p4) (hp4_103 : p4 ≤ 103) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hdef4 : s2 * powerSum p3 e3 * powerSum p4 e4 < 2 * (c2 * p3 ^ e3 * p4 ^ e4))
    (hdef5 : s2 * powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5 <
      2 * (c2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5))
    (hn21 : c2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 < 10 ^ 21)
    (hab : 2 * (c2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) <
      s2 * powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5 * powerSum p6 e6)
    (hprev : s2 * powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5 * powerSum p6 (e6 - 1) <
      2 * (c2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ (e6 - 1)))
    (hnd3 : powerSum p3 e3 % 3 ≠ 0) (hnd4 : powerSum p4 e4 % 3 ≠ 0)
    (hnd5 : powerSum p5 e5 % 3 ≠ 0) (hnd6 : powerSum p6 e6 % 3 ≠ 0)
    (hchk : checkE3Loop c2 s2 p3 M fuel (p3 ^ 1) (powerSum p3 1) = true) :
    s2 * powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5 * powerSum p6 e6 -
      2 * (c2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) ∉ M := by
  have hp3_odd : p3 % 2 = 1 := hp3.eq_two_or_odd.resolve_left (by omega)
  have hp4_odd : p4 % 2 = 1 := hp4.eq_two_or_odd.resolve_left (by omega)
  have hp5_odd : p5 % 2 = 1 := hp5.eq_two_or_odd.resolve_left (by omega)
  have hp6_odd : p6 % 2 = 1 := hp6.eq_two_or_odd.resolve_left (by omega)
  have haux : ∀ fuel k, 1 ≤ k → k ≤ e3 →
      checkE3Loop c2 s2 p3 M fuel (p3 ^ k) (powerSum p3 k) = true →
      s2 * powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5 * powerSum p6 e6 -
        2 * (c2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) ∉ M := by
    intro fuel
    induction fuel with
    | zero => intro k _ _ h; simp [checkE3Loop] at h
    | succ f ih =>
      intro k hk1 hke h
      simp only [checkE3Loop] at h
      by_cases hbig : 10 ^ 21 ≤ c2 * p3 ^ k * (p3 + 2) * (p3 + 4) * (p3 + 6)
      · exfalso
        have h1 : c2 * p3 ^ k ≤ c2 * p3 ^ e3 :=
          Nat.mul_le_mul_left c2 (Nat.pow_le_pow_right hp3.pos hke)
        have h2 : p3 + 2 ≤ p4 ^ e4 := le_trans (by omega) (le_self_pow₀ hp4.pos (by omega))
        have h3 : p3 + 4 ≤ p5 ^ e5 := le_trans (by omega) (le_self_pow₀ hp5.pos (by omega))
        have h4 : p3 + 6 ≤ p6 ^ e6 := le_trans (by omega) (le_self_pow₀ hp6.pos (by omega))
        have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
        omega
      · simp only [hbig, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
        by_cases hkeq : k = e3
        · subst hkeq
          rcases h.1 with (h0 | hgcd) | hp4chk
          · exact absurd h0 hnd3
          · exact gcdOk_sound
              (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _) _) _)
              (by
                have h1 : Nat.gcd (s2 * powerSum p3 k) (2 * (c2 * p3 ^ k)) ∣ 2 * (c2 * p3 ^ k) :=
                  Nat.gcd_dvd_right _ _
                have heq : 2 * (c2 * p3 ^ k * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) =
                    2 * (c2 * p3 ^ k) * (p4 ^ e4 * p5 ^ e5 * p6 ^ e6) := by ring
                rw [heq]; exact dvd_mul_of_dvd_left h1 _)
              hab hgcd
          · exact checkP4List_sound hp3 hp4 hp5 hp6 h34 h45 h56 hp4_11 hp4_103 he4 he5 he6
              hdef4 hdef5 hn21 hab hprev hnd4 hnd5 hnd6 hp4chk
        · have hnext : checkE3Loop c2 s2 p3 M f (p3 ^ (k + 1)) (powerSum p3 (k + 1)) = true := by
            have h1 : p3 ^ k * p3 = p3 ^ (k + 1) := (pow_succ p3 k).symm
            have h2 : 1 + p3 * powerSum p3 k = powerSum p3 (k + 1) := (powerSum_succ_eq p3 k).symm
            rw [← h1, ← h2]; exact h.2
          exact ih (k + 1) (by omega) (by omega) hnext
  exact haux fuel 1 le_rfl he3 hchk

private lemma checkE2Loop_sound {p3 p4 p5 p6 e2 e3 e4 e5 e6 : ℕ} {M : List ℕ} {fuel : ℕ}
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h53 : 5 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hp4_11 : 11 ≤ p4) (hp4_103 : p4 ≤ 103)
    (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hdef4 : 4 * powerSum 5 e2 * powerSum p3 e3 * powerSum p4 e4 <
      2 * (3 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4))
    (hdef5 : 4 * powerSum 5 e2 * powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5 <
      2 * (3 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5))
    (hn21 : 3 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 < 10 ^ 21)
    (hab : 2 * (3 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) <
      4 * powerSum 5 e2 * powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5 * powerSum p6 e6)
    (hprev : 4 * powerSum 5 e2 * powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5 * powerSum p6 (e6 - 1) <
      2 * (3 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ (e6 - 1)))
    (hnd2 : powerSum 5 e2 % 3 ≠ 0) (hnd3 : powerSum p3 e3 % 3 ≠ 0)
    (hnd4 : powerSum p4 e4 % 3 ≠ 0) (hnd5 : powerSum p5 e5 % 3 ≠ 0) (hnd6 : powerSum p6 e6 % 3 ≠ 0)
    (hchk : checkE2Loop p3 M fuel 25 31 = true) :
    4 * powerSum 5 e2 * powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5 * powerSum p6 e6 -
      2 * (3 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) ∉ M := by
  have he2_even : e2 % 2 = 0 := by
    have := powerSum_5_mod3 e2
    by_cases hev : e2 % 2 = 0
    · exact hev
    · simp [hev] at this; exact absurd this hnd2
  have hp3_odd : p3 % 2 = 1 := hp3.eq_two_or_odd.resolve_left (by omega)
  have hp4_odd : p4 % 2 = 1 := hp4.eq_two_or_odd.resolve_left (by omega)
  have hp5_odd : p5 % 2 = 1 := hp5.eq_two_or_odd.resolve_left (by omega)
  have hp6_odd : p6 % 2 = 1 := hp6.eq_two_or_odd.resolve_left (by omega)
  have haux : ∀ fuel k, 2 * k ≤ e2 →
      checkE2Loop p3 M fuel (5 ^ (2 * k)) (powerSum 5 (2 * k)) = true →
      4 * powerSum 5 e2 * powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5 * powerSum p6 e6 -
        2 * (3 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) ∉ M := by
    intro fuel
    induction fuel with
    | zero => intro k _ h; simp [checkE2Loop] at h
    | succ f ih =>
      intro k hke h
      simp only [checkE2Loop] at h
      by_cases hbig : 10 ^ 21 ≤ 3 * 5 ^ (2 * k) * p3 * (p3 + 2) * (p3 + 4) * (p3 + 6)
      · exfalso
        have h1 : 3 * 5 ^ (2 * k) ≤ 3 * 5 ^ e2 :=
          Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide) hke)
        have h2 : p3 ≤ p3 ^ e3 := le_self_pow₀ hp3.pos (by omega)
        have h3 : p3 + 2 ≤ p4 ^ e4 := le_trans (by omega) (le_self_pow₀ hp4.pos (by omega))
        have h4 : p3 + 4 ≤ p5 ^ e5 := le_trans (by omega) (le_self_pow₀ hp5.pos (by omega))
        have h5 : p3 + 6 ≤ p6 ^ e6 := le_trans (by omega) (le_self_pow₀ hp6.pos (by omega))
        have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5
        omega
      · simp only [hbig, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
        by_cases hkeq : 2 * k = e2
        · rw [hkeq] at h
          rcases h.1 with (h0 | hgcd) | h3chk
          · exact absurd h0 hnd2
          · exact gcdOk_sound
              (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                (Nat.gcd_dvd_left _ _) _) _) _) _)
              (by
                have h1 : Nat.gcd (4 * powerSum 5 e2) (2 * (3 * 5 ^ e2)) ∣ 2 * (3 * 5 ^ e2) :=
                  Nat.gcd_dvd_right _ _
                have heq : 2 * (3 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) =
                    2 * (3 * 5 ^ e2) * (p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) := by ring
                rw [heq]; exact dvd_mul_of_dvd_left h1 _)
              hab hgcd
          · have h3chk' : checkE3Loop (3 * 5 ^ e2) (4 * powerSum 5 e2) p3 M 30 (p3 ^ 1) (powerSum p3 1) = true := by
              have h1 : p3 ^ 1 = p3 := pow_one p3
              have h2 : powerSum p3 1 = 1 + p3 := by simp [powerSum]
              rw [h1, h2]; exact h3chk
            exact checkE3Loop_sound hp3 hp4 hp5 hp6 h53 h34 h45 h56 hp4_11 hp4_103 he3 he4 he5 he6
              hdef4 hdef5 hn21 hab hprev hnd3 hnd4 hnd5 hnd6 h3chk'
        · have hnext : checkE2Loop p3 M f (5 ^ (2 * (k + 1))) (powerSum 5 (2 * (k + 1))) = true := by
            have h1 : 5 ^ (2 * k) * 25 = 5 ^ (2 * (k + 1)) := by
              rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; norm_num
            have h2 : 1 + 5 * (1 + 5 * powerSum 5 (2 * k)) = powerSum 5 (2 * (k + 1)) := by
              rw [show 2 * (k + 1) = 2 * k + 2 by omega, powerSum_add2]
            rw [← h1, ← h2]; exact h.2
          exact ih (k + 1) (by omega) hnext
  have h25 : 5 ^ (2 * 1) = 25 := by decide
  have h31 : powerSum 5 (2 * 1) = 31 := by decide
  exact haux fuel 1 (by omega) (by rw [h25, h31]; exact hchk)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private lemma no3_chk_7 : checkE2Loop 7 [2, 14] 20 25 31 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private lemma no3_chk_11 : checkE2Loop 11 [2, 10, 22] 20 25 31 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private lemma no3_chk_13 : checkE2Loop 13 [2, 10, 50] 20 25 31 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private lemma no3_chk_17 : checkE2Loop 17 [2, 10, 14] 20 25 31 = true := by decide +kernel

/- ### Section 6: Putting everything together for `delta ∉ M` and `n.Pseudoperfect` -/

private lemma delta_not_mem_M {n p3 p4 p5 p6 e2 e3 e4 e5 e6 : ℕ} {M M2 : List ℕ}
    (hn21 : n < 10 ^ 21) (ho : Odd n) (ha : n.Abundant)
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h53 : 5 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hp4_103 : p4 ≤ 103)
    (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hn : n = 3 ^ 1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6)
    (hM_mod4 : ∀ x ∈ M, x % 4 = 2 → x % 3 ≠ 0 → x ∈ M2)
    (hM_no612 : ∀ x ∈ M, x % 12 ≠ 6)
    (hchk : checkE2Loop p3 M2 20 25 31 = true) :
    (∑ d ∈ n.divisors, d) - 2 * n ∉ M := by
  set sn := ∑ d ∈ n.divisors, d
  have hsn_eq : sn = 4 * powerSum 5 e2 * powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5 * powerSum p6 e6 := by
    have h := sigma_eq_prod_six (by decide) (by decide) hp3 hp4 hp5 hp6 (by decide) h53 h34 h45 h56 hn
    have h3 : powerSum 3 1 = 4 := by decide
    dsimp only [sn]; rw [h, h3]
  have hsn_gt : 2 * n < sn := Nat.abundant_iff_sum_divisors.mp ha
  have h4sn : 4 ∣ sn := by
    rw [hsn_eq]
    exact ⟨powerSum 5 e2 * powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5 * powerSum p6 e6, by ring⟩
  have hdelta_mod4 : (sn - 2 * n) % 4 = 2 := by
    obtain ⟨k, hk⟩ := ho; obtain ⟨j, hj⟩ := h4sn; omega
  have h3n : 3 ∣ n := ⟨5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6, by rw [hn]; ring⟩
  by_cases h3sn : 3 ∣ sn
  · intro hmem
    have hdelta_mod12 : (sn - 2 * n) % 12 = 6 := by
      obtain ⟨a, ha'⟩ := h3n
      obtain ⟨b, hb'⟩ := h3sn
      omega
    exact hM_no612 _ hmem hdelta_mod12
  · intro hmem
    have hdelta_mod3 : (sn - 2 * n) % 3 ≠ 0 := by
      intro h0
      obtain ⟨a, ha'⟩ := h3n
      have : sn % 3 = 0 := by omega
      exact h3sn (Nat.dvd_of_mod_eq_zero this)
    have hmem2 : sn - 2 * n ∈ M2 := hM_mod4 _ hmem hdelta_mod4 hdelta_mod3
    have hnd2 : powerSum 5 e2 % 3 ≠ 0 := fun h0 => h3sn (by
      rw [hsn_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) 4) _) _) _) _)
    have hnd3 : powerSum p3 e3 % 3 ≠ 0 := fun h0 => h3sn (by
      rw [hsn_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _) _) _)
    have hnd4 : powerSum p4 e4 % 3 ≠ 0 := fun h0 => h3sn (by
      rw [hsn_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _) _)
    have hnd5 : powerSum p5 e5 % 3 ≠ 0 := fun h0 => h3sn (by
      rw [hsn_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _)
    have hnd6 : powerSum p6 e6 % 3 ≠ 0 := fun h0 => h3sn (by
      rw [hsn_eq]; exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _)
    -- Extract deficient inequalities for c4, m, and n/p6
    set c4 := 3 ^ 1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4
    set m := c4 * p5 ^ e5
    have hc4_pos : 0 < c4 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide)
      (pow_pos (by decide) _)) (pow_pos hp3.pos _)) (pow_pos hp4.pos _)
    have hm_pos : 0 < m := Nat.mul_pos hc4_pos (pow_pos hp5.pos _)
    have hdef_c4 : c4.Deficient := hdef c4 (Nat.mem_properDivisors.mpr ⟨⟨p5 ^ e5 * p6 ^ e6, by rw [hn]; ring⟩,
      by
        have hgt1 : 1 < p5 ^ e5 * p6 ^ e6 := by
          have : 1 < p5 ^ e5 := one_lt_pow₀ hp5.one_lt (by omega)
          have : 1 ≤ p6 ^ e6 := Nat.one_le_pow _ _ hp6.pos
          nlinarith
        rw [hn]; calc c4 < c4 * (p5 ^ e5 * p6 ^ e6) := lt_mul_of_one_lt_right hc4_pos hgt1
          _ = c4 * p5 ^ e5 * p6 ^ e6 := by ring⟩)
    have hdef_m : m.Deficient := hdef m (Nat.mem_properDivisors.mpr ⟨⟨p6 ^ e6, by rw [hn]⟩,
      by rw [hn]; exact lt_mul_of_one_lt_right hm_pos (one_lt_pow₀ hp6.one_lt (by omega))⟩)
    have hdef_prev : (m * p6 ^ (e6 - 1)).Deficient := hdef (m * p6 ^ (e6 - 1)) (Nat.mem_properDivisors.mpr ⟨
      ⟨p6, by
        have hpow : p6 ^ e6 = p6 ^ (e6 - 1) * p6 := by
          cases e6 with | zero => omega | succ j => exact pow_succ p6 j
        rw [hn, hpow]; ring⟩,
      by
        have hpow : p6 ^ (e6 - 1) < p6 ^ e6 := Nat.pow_lt_pow_right hp6.one_lt (by omega)
        rw [hn]; exact Nat.mul_lt_mul_of_pos_left hpow hm_pos⟩)
    have hs_c4 : ∑ d ∈ c4.divisors, d = 4 * powerSum 5 e2 * powerSum p3 e3 * powerSum p4 e4 := by
      have h := sigma_eq_prod_four (by decide) (by decide) hp3 hp4 (by decide) h53 h34 (rfl : c4 = _)
      have h3 : powerSum 3 1 = 4 := by decide
      rw [h, h3]
    have hs_m : ∑ d ∈ m.divisors, d = 4 * powerSum 5 e2 * powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5 := by
      have h := sigma_eq_prod_five (by decide) (by decide) hp3 hp4 hp5 (by decide) h53 h34 h45 (rfl : m = _)
      have h3 : powerSum 3 1 = 4 := by decide
      rw [h, h3]
    have hs_prev : ∑ d ∈ (m * p6 ^ (e6 - 1)).divisors, d =
        4 * powerSum 5 e2 * powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5 * powerSum p6 (e6 - 1) := by
      have h := sigma_eq_prod_six (by decide) (by decide) hp3 hp4 hp5 hp6 (by decide) h53 h34 h45 h56
        (rfl : m * p6 ^ (e6 - 1) = _)
      have h3 : powerSum 3 1 = 4 := by decide
      rw [h, h3]
    have hdef4' : 4 * powerSum 5 e2 * powerSum p3 e3 * powerSum p4 e4 <
        2 * (3 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4) := by
      have := deficient_sum_divisors hdef_c4; rw [hs_c4] at this; simpa [c4] using this
    have hdef5' : 4 * powerSum 5 e2 * powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5 <
        2 * (3 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) := by
      have := deficient_sum_divisors hdef_m; rw [hs_m] at this; simpa [m, c4] using this
    have hprev' : 4 * powerSum 5 e2 * powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5 * powerSum p6 (e6 - 1) <
        2 * (3 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ (e6 - 1)) := by
      have := deficient_sum_divisors hdef_prev; rw [hs_prev] at this; simpa [m, c4] using this
    have hn_eq2 : n = 3 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 := by
      rw [hn]; ring
    rw [hn_eq2] at hn21 hsn_gt
    rw [hsn_eq] at hsn_gt
    rw [hsn_eq, hn_eq2] at hmem2
    have hp3_7 : 7 ≤ p3 := next_prime_ge 6 7 hp3 (by omega) (by decide)
    have hp4_11 : 11 ≤ p4 := next_prime_ge 8 11 hp4 (by omega) (by decide)
    exact checkE2Loop_sound hp3 hp4 hp5 hp6 h53 h34 h45 h56 hp4_11 hp4_103 he2 he3 he4 he5 he6
      hdef4' hdef5' hn21 hsn_gt hprev' hnd2 hnd3 hnd4 hnd5 hnd6 hchk hmem2

/- Master completion lemma: given `c4` covered with `(A, M)` and ratio <= 4, scale by `p5^e5` and bridge by `p6^e6`! -/
private lemma finish_from_c4_jump {n p3 p4 p5 p6 e2 e3 e4 e5 e6 A : ℕ} {M : List ℕ}
    (hn21 : n < 10 ^ 21) (ha : n.Abundant) (hdef : ∀ d ∈ n.properDivisors, d.Deficient)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h53 : 5 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hp3_cases : p3 = 7 ∨ p3 = 11 ∨ p3 = 13 ∨ p3 = 17) (hp4_103 : p4 ≤ 103)
    (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hn : n = 3 ^ 1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6)
    (hA1 : 1 ≤ A) (hA23 : A ≤ 23) (hMlt : ∀ x ∈ M, x < A)
    (hMgap : ∀ t ∈ M, 2 ≤ t ∧ t - 1 ∉ M ∧ t - 2 ∉ M)
    (hcov_c4 : ∀ k, k ≤ (∑ d ∈ (3 ^ 1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4).properDivisors, d) - A →
      k ∉ M → IsSubsetSum (3 ^ 1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4).properDivisors k)
    (hdense_c4 : ∀ x, 1 ≤ x → x ≤ 3 ^ 1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 →
      ∃ d, d ∣ 3 ^ 1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 ∧ d ≤ x ∧ x ≤ 4 * d)
    (hdeltaM : (∑ d ∈ n.divisors, d) - 2 * n ∉ M) :
    n.Pseudoperfect := by
  have hp3_7 : 7 ≤ p3 := next_prime_ge 6 7 hp3 (by omega) (by decide)
  have hp4_11 : 11 ≤ p4 := next_prime_ge 8 11 hp4 (by omega) (by decide)
  have hp5_13 : 13 ≤ p5 := next_prime_ge 12 13 hp5 (by omega) (by decide)
  have hp6_17 : 17 ≤ p6 := next_prime_ge 14 17 hp6 (by omega) (by decide)
  set c4 := 3 ^ 1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4
  set m := c4 * p5 ^ e5
  have hc4_ge : 1155 ≤ c4 := by
    have h2 : 5 ≤ 5 ^ e2 := le_self_pow₀ (by decide) (by omega)
    have h3 : 7 ≤ p3 ^ e3 := le_trans hp3_7 (le_self_pow₀ hp3.pos (by omega))
    have h4 : 11 ≤ p4 ^ e4 := le_trans hp4_11 (le_self_pow₀ hp4.pos (by omega))
    have h23 : 35 ≤ 5 ^ e2 * p3 ^ e3 := Nat.mul_le_mul h2 h3
    have h234 : 385 ≤ 5 ^ e2 * p3 ^ e3 * p4 ^ e4 := Nat.mul_le_mul h23 h4
    have hc4_eq : c4 = 3 * (5 ^ e2 * p3 ^ e3 * p4 ^ e4) := by dsimp only [c4]; ring
    omega
  have hm_ge : 15000 ≤ m := by
    have h5 : 13 ≤ p5 ^ e5 := le_trans hp5_13 (le_self_pow₀ hp5.pos (by omega))
    have := Nat.mul_le_mul hc4_ge h5
    dsimp only [m]; omega
  have hc4_pos : 0 < c4 := by omega
  have hm_pos : 0 < m := by omega
  have hdef_c4 : c4.Deficient := hdef c4 (Nat.mem_properDivisors.mpr ⟨⟨p5 ^ e5 * p6 ^ e6, by rw [hn]; ring⟩,
    by
      have hgt1 : 1 < p5 ^ e5 * p6 ^ e6 := by
        have : 1 < p5 ^ e5 := one_lt_pow₀ hp5.one_lt (by omega)
        have : 1 ≤ p6 ^ e6 := Nat.one_le_pow _ _ hp6.pos
        nlinarith
      rw [hn]; calc c4 < c4 * (p5 ^ e5 * p6 ^ e6) := lt_mul_of_one_lt_right hc4_pos hgt1
        _ = c4 * p5 ^ e5 * p6 ^ e6 := by ring⟩)
  have hdef_m : m.Deficient := hdef m (Nat.mem_properDivisors.mpr ⟨⟨p6 ^ e6, by rw [hn]⟩,
    by rw [hn]; exact lt_mul_of_one_lt_right hm_pos (one_lt_pow₀ hp6.one_lt (by omega))⟩)
  have hdef_prev : (m * p6 ^ (e6 - 1)).Deficient := hdef (m * p6 ^ (e6 - 1)) (Nat.mem_properDivisors.mpr ⟨
    ⟨p6, by
      have hpow : p6 ^ e6 = p6 ^ (e6 - 1) * p6 := by
        cases e6 with | zero => omega | succ j => exact pow_succ p6 j
      rw [hn, hpow]; ring⟩,
    by
      have hpow : p6 ^ (e6 - 1) < p6 ^ e6 := Nat.pow_lt_pow_right hp6.one_lt (by omega)
      rw [hn]; exact Nat.mul_lt_mul_of_pos_left hpow hm_pos⟩)
  have hd4_ge6 := d4_ge_six hn21 hp3 hp4 hp5 hp6 h53 h34 h45 h56 he2 he3 he4 he5 he6
    hp3_cases hp4_103 hn hdef_m hdef_c4
  set s4 := ∑ d ∈ c4.divisors, d
  set S4 := ∑ d ∈ c4.properDivisors, d
  have hS4_eq : s4 = S4 + c4 := Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hs4_lt : s4 < 2 * c4 := deficient_sum_divisors hdef_c4
  have hsn_c4 : ∑ d ∈ n.divisors, d = s4 * powerSum p5 e5 * powerSum p6 e6 := by
    have h1 := sigma_eq_prod_six (by decide) (by decide) hp3 hp4 hp5 hp6 (by decide) h53 h34 h45 h56 hn
    have h2 := sigma_eq_prod_four (by decide) (by decide) hp3 hp4 (by decide) h53 h34 (rfl : c4 = _)
    rw [h1, ← h2]
  have hs4_lb : 384 * c4 < 221 * s4 := by
    have hgt : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
    rw [hsn_c4, hn] at hgt
    have hc5 := powerSum_step_le_ceil (by decide : 2 ≤ 13) hp5_13 (e := e5)
    have hc6 := powerSum_step_le_ceil (by decide : 2 ≤ 17) hp6_17 (e := e6)
    have h1 : 2 * (c4 * p5 ^ e5 * p6 ^ e6) * (12 * 16) <
        (s4 * powerSum p5 e5 * powerSum p6 e6) * (12 * 16) :=
      Nat.mul_lt_mul_of_pos_right hgt (by decide)
    have h2 : (s4 * powerSum p5 e5 * powerSum p6 e6) * (12 * 16) ≤
        (s4 * 13 * 17) * (p5 ^ e5 * p6 ^ e6) := by
      have hL : (s4 * powerSum p5 e5 * powerSum p6 e6) * (12 * 16) =
          s4 * (powerSum p5 e5 * 12) * (powerSum p6 e6 * 16) := by ring
      have hR : (s4 * 13 * 17) * (p5 ^ e5 * p6 ^ e6) =
          s4 * (13 * p5 ^ e5) * (17 * p6 ^ e6) := by ring
      rw [hL, hR]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left s4 hc5) hc6
    have h3 : (384 * c4) * (p5 ^ e5 * p6 ^ e6) < (221 * s4) * (p5 ^ e5 * p6 ^ e6) := by
      have hL2 : 2 * (c4 * p5 ^ e5 * p6 ^ e6) * (12 * 16) = (384 * c4) * (p5 ^ e5 * p6 ^ e6) := by ring
      have hR2 : (s4 * 13 * 17) * (p5 ^ e5 * p6 ^ e6) = (221 * s4) * (p5 ^ e5 * p6 ^ e6) := by ring
      rw [← hL2, ← hR2]
      exact lt_of_lt_of_le h1 h2
    exact Nat.lt_of_mul_lt_mul_right h3
  have hp5_ub : (2 * c4 - s4) * (p5 * p5 - 1) < s4 * (2 * p5 + 1) := by
    have hgt : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
    rw [hsn_c4, hn] at hgt
    have hbd := step_abundant_two hp5 hp6 h56 (by omega) le_rfl hgt
    have h1 : (p5 - 1) * (p5 + 1) = p5 * p5 - 1 := by
      have hp1 : (p5 - 1) + 1 = p5 := by omega
      have hp2 : p5 + 1 = (p5 - 1) + 2 := by omega
      have heq : (p5 - 1) * (p5 + 1) + 1 = p5 * p5 := by
        calc (p5 - 1) * (p5 + 1) + 1 = (p5 - 1) * ((p5 - 1) + 2) + 1 := by rw [hp2]
          _ = ((p5 - 1) + 1) * ((p5 - 1) + 1) := by ring
          _ = p5 * p5 := by rw [hp1]
      omega
    have h2 : p5 * (p5 + 2) = (p5 * p5 - 1) + (2 * p5 + 1) := by
      have : 1 ≤ p5 * p5 := Nat.mul_pos hp5.pos hp5.pos
      have : p5 * (p5 + 2) = p5 * p5 + 2 * p5 := by ring
      omega
    have hbd' : 2 * c4 * (p5 * p5 - 1) < s4 * ((p5 * p5 - 1) + (2 * p5 + 1)) := by
      have hL : 2 * c4 * (p5 - 1) * (p5 + 1) = 2 * c4 * ((p5 - 1) * (p5 + 1)) := by ring
      have hR : s4 * p5 * (p5 + 2) = s4 * (p5 * (p5 + 2)) := by ring
      rw [hL, hR, h1, h2] at hbd; exact hbd
    have hle_mul : s4 * (p5 * p5 - 1) ≤ 2 * c4 * (p5 * p5 - 1) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.mul_sub_right_distrib]
    rw [mul_add] at hbd'
    omega
  have hp5_le_1 : p5 ≤ S4 - 2 * A + 1 := by
    have h1 : 6 * (p5 * p5 - 1) < s4 * (2 * p5 + 1) :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ hd4_ge6) hp5_ub
    have h2 : 6 * (p5 * p5) ≤ s4 * (2 * p5 + 1) + 6 := by
      have : 1 ≤ p5 * p5 := Nat.mul_pos hp5.pos hp5.pos
      omega
    have h3 : 6 * p5 * p5 ≤ (2 * s4) * p5 + s4 + 6 := by linarith
    have h4 : 6 * p5 ≤ 2 * s4 + s4 / 13 + 2 := by
      by_contra! hgt
      have hge : 2 * s4 + s4 / 13 + 3 ≤ 6 * p5 := by omega
      have hmul : (2 * s4 + s4 / 13 + 3) * p5 ≤ (6 * p5) * p5 := Nat.mul_le_mul_right p5 hge
      have hdiv : s4 < (s4 / 13 + 1) * 13 := by have := Nat.div_add_mod s4 13; have := Nat.mod_lt s4 (by decide : 0 < 13); omega
      have hdiv2 : (s4 / 13 + 1) * 13 ≤ (s4 / 13 + 1) * p5 := Nat.mul_le_mul_left _ hp5_13
      nlinarith only [h3, hmul, hdiv, hdiv2, hp5_13]
    omega
  have hp5_le_2 : 2 * p5 ≤ s4 - 2 * A + 1 := by
    have : 2 * (S4 - 2 * A + 1) ≤ s4 - 2 * A + 1 := by omega
    omega
  have hp5_or : 2 * p5 ≤ S4 - 2 * A + 1 ∨ (2 * c4 - s4) + 2 * A ≤ p5 + 1 := by
    by_cases h1 : 2 * p5 ≤ S4 - 2 * A + 1
    · exact Or.inl h1
    · right
      have hp5_350 : 350 ≤ p5 := by omega
      have hd4_lt16 : 2 * c4 - s4 < 16 := by
        by_contra! hge16
        have h16 : 16 * (p5 * p5 - 1) < s4 * (2 * p5 + 1) :=
          lt_of_le_of_lt (Nat.mul_le_mul_right _ hge16) hp5_ub
        have h16' : 16 * (p5 * p5) ≤ (2 * s4) * p5 + s4 + 16 := by
          have : 1 ≤ p5 * p5 := Nat.mul_pos hp5.pos hp5.pos
          have hsub : 16 * (p5 * p5 - 1) = 16 * (p5 * p5) - 16 := by rw [Nat.mul_sub_left_distrib, mul_one]
          have hexp : s4 * (2 * p5 + 1) = (2 * s4) * p5 + s4 := by ring
          omega
        have hbig : 2 * s4 + s4 / 100 + 2 ≤ 16 * p5 := by omega
        have hmul : (2 * s4 + s4 / 100 + 2) * p5 ≤ (16 * p5) * p5 := Nat.mul_le_mul_right p5 hbig
        have hdiv : s4 < (s4 / 100 + 1) * 100 := by have := Nat.div_add_mod s4 100; have := Nat.mod_lt s4 (by decide : 0 < 100); omega
        have hdiv2 : (s4 / 100 + 1) * 100 ≤ (s4 / 100 + 1) * p5 := Nat.mul_le_mul_left _ (by omega)
        nlinarith only [h16', hmul, hdiv, hdiv2, hp5_350]
      omega
  have hcop5 : p5.Coprime c4 := by
    have hcop : ∀ a : ℕ, a.Prime → a < p5 → p5.Coprime a := fun a ha hlt =>
      (hp5.coprime_iff_not_dvd).mpr (fun hd => by have := (Nat.prime_dvd_prime_iff_eq hp5 ha).mp hd; omega)
    exact ((((hcop 3 (by decide) (by omega)).pow_right 1).mul_right
      ((hcop 5 (by decide) (by omega)).pow_right e2)).mul_right
      ((hcop p3 hp3 (by omega)).pow_right e3)).mul_right ((hcop p4 hp4 h45).pow_right e4)
  have hcov_m : ∀ k, k ≤ (∑ d ∈ m.properDivisors, d) - A → k ∉ M → IsSubsetSum m.properDivisors k := by
    have hm_comm : m = p5 ^ e5 * c4 := by dsimp only [m]; ring
    rw [hm_comm]
    exact properDivisors_covers_fresh_jump hp5 (by omega) hcop5 hc4_pos hdef_c4 hMlt hMgap
      (by omega) (by omega) hp5_le_1 hp5_le_2 hp5_or hcov_c4
  have hdense_m : ∀ x, 1 ≤ x → x ≤ m → ∃ d, d ∣ m ∧ d ≤ x ∧ x ≤ 5 * d := by
    have hp5_fac : ∀ p ∈ (p5 ^ e5).primeFactors, p ≤ 4 * c4 := by
      intro p hp
      have hp_eq : p = p5 := by
        have hmem := Nat.mem_primeFactors.mp hp
        exact (Nat.prime_dvd_prime_iff_eq hmem.1 hp5).mp (hmem.1.dvd_of_dvd_pow hmem.2.1)
      subst hp_eq
      omega
    exact dense_divisors_mul_gen (by omega) (by decide) (pow_pos hp5.pos e5) hp5_fac hdense_c4
  have hcop6 : m.Coprime p6 := by
    have hcop : ∀ a : ℕ, a.Prime → a < p6 → a.Coprime p6 := fun a ha hlt =>
      (ha.coprime_iff_not_dvd).mpr (fun hd => by have := (Nat.prime_dvd_prime_iff_eq ha hp6).mp hd; omega)
    exact (((((hcop 3 (by decide) (by omega)).pow_left 1).mul_left
      ((hcop 5 (by decide) (by omega)).pow_left e2)).mul_left
      ((hcop p3 hp3 (by omega)).pow_left e3)).mul_left
      ((hcop p4 hp4 (by omega)).pow_left e4)).mul_left ((hcop p5 hp5 h56).pow_left e5)
  have hm_odd : Odd m := by
    have h3 : Odd (3 ^ 1) := by decide
    have h5 : Odd (5 ^ e2) := Odd.pow (by decide)
    have h3' : Odd (p3 ^ e3) := Odd.pow (hp3.odd_of_ne_two (by omega))
    have h4' : Odd (p4 ^ e4) := Odd.pow (hp4.odd_of_ne_two (by omega))
    have h5' : Odd (p5 ^ e5) := Odd.pow (hp5.odd_of_ne_two (by omega))
    exact (((h3.mul h5).mul h3').mul h4').mul h5'
  have h4sigm : 4 ∣ ∑ d ∈ m.divisors, d := by
    have h := sigma_eq_prod_five (by decide) (by decide) hp3 hp4 hp5 (by decide) h53 h34 h45 (rfl : m = _)
    have h3 : powerSum 3 1 = 4 := by decide
    rw [h, h3]
    exact ⟨powerSum 5 e2 * powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5, by ring⟩
  have hn_eq : n = m * p6 ^ e6 := hn
  rw [hn_eq] at ha hdeltaM ⊢
  exact pseudoperfect_of_bridge_H1 hm_ge hA1 (by omega) hMlt hp6 hp6_17 hcop6 he6 hm_odd h4sigm
    ha hdef_m hdef_prev hcov_m hdense_m hdeltaM

/- Version for p3 = 13, 17 where p5 <= 43 and M has run <= 5 -/
private lemma finish_from_c4_small {n p3 p4 p5 p6 e2 e3 e4 e5 e6 A r : ℕ} {M : List ℕ}
    (ha : n.Abundant) (hdef : ∀ d ∈ n.properDivisors, d.Deficient)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h53 : 5 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hn : n = 3 ^ 1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6)
    (hA1 : 1 ≤ A) (hA55 : A ≤ 55) (hMlt : ∀ x ∈ M, x < A)
    (hshift : ∀ t ∈ M, ∃ j ∈ List.range (r + 1), 1 ≤ j ∧ j ≤ t ∧ t - j ∉ M)
    (hp5_bd : (r + 1) * p5 ≤ (∑ d ∈ (3 ^ 1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4).properDivisors, d) - 2 * A + 1)
    (h4A : 4 * A ≤ ∑ d ∈ (3 ^ 1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4).properDivisors, d)
    (hc4_ge : 3000 ≤ 3 ^ 1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4)
    (hp5_le_c4 : p5 ≤ 4 * (3 ^ 1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4))
    (hcov_c4 : ∀ k, k ≤ (∑ d ∈ (3 ^ 1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4).properDivisors, d) - A →
      k ∉ M → IsSubsetSum (3 ^ 1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4).properDivisors k)
    (hdense_c4 : ∀ x, 1 ≤ x → x ≤ 3 ^ 1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 →
      ∃ d, d ∣ 3 ^ 1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 ∧ d ≤ x ∧ x ≤ 4 * d)
    (hdeltaM : (∑ d ∈ n.divisors, d) - 2 * n ∉ M) :
    n.Pseudoperfect := by
  set c4 := 3 ^ 1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4
  set m := c4 * p5 ^ e5
  have hc4_pos : 0 < c4 := by omega
  have hp3_7 : 7 ≤ p3 := next_prime_ge 6 7 hp3 (by omega) (by decide)
  have hp4_11 : 11 ≤ p4 := next_prime_ge 8 11 hp4 (by omega) (by decide)
  have hp5_13 : 13 ≤ p5 := next_prime_ge 12 13 hp5 (by omega) (by decide)
  have hp6_17 : 17 ≤ p6 := next_prime_ge 14 17 hp6 (by omega) (by decide)
  have hm_ge : 15000 ≤ m := by
    have h5 : 13 ≤ p5 ^ e5 := le_trans hp5_13 (le_self_pow₀ hp5.pos (by omega))
    have := Nat.mul_le_mul hc4_ge h5
    dsimp only [m]; omega
  have hm_pos : 0 < m := by omega
  have hdef_m : m.Deficient := hdef m (Nat.mem_properDivisors.mpr ⟨⟨p6 ^ e6, by rw [hn]⟩,
    by rw [hn]; exact lt_mul_of_one_lt_right hm_pos (one_lt_pow₀ hp6.one_lt (by omega))⟩)
  have hdef_prev : (m * p6 ^ (e6 - 1)).Deficient := hdef (m * p6 ^ (e6 - 1)) (Nat.mem_properDivisors.mpr ⟨
    ⟨p6, by
      have hpow : p6 ^ e6 = p6 ^ (e6 - 1) * p6 := by
        cases e6 with | zero => omega | succ j => exact pow_succ p6 j
      rw [hn, hpow]; ring⟩,
    by
      have hpow : p6 ^ (e6 - 1) < p6 ^ e6 := Nat.pow_lt_pow_right hp6.one_lt (by omega)
      rw [hn]; exact Nat.mul_lt_mul_of_pos_left hpow hm_pos⟩)
  have h3c4 : 3 * c4 ≤ 2 * ∑ d ∈ c4.divisors, d := by
    have hgt : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
    have hsn : ∑ d ∈ n.divisors, d = (∑ d ∈ c4.divisors, d) * powerSum p5 e5 * powerSum p6 e6 := by
      have h1 := sigma_eq_prod_six (by decide) (by decide) hp3 hp4 hp5 hp6 (by decide) h53 h34 h45 h56 hn
      have h2 := sigma_eq_prod_four (by decide) (by decide) hp3 hp4 (by decide) h53 h34 (rfl : c4 = _)
      rw [h1, ← h2]
    rw [hsn, hn] at hgt
    have hc5 := powerSum_step_le_ceil (by decide : 2 ≤ 13) hp5_13 (e := e5)
    have hc6 := powerSum_step_le_ceil (by decide : 2 ≤ 17) hp6_17 (e := e6)
    have h1 : 2 * (c4 * p5 ^ e5 * p6 ^ e6) * (12 * 16) <
        ((∑ d ∈ c4.divisors, d) * powerSum p5 e5 * powerSum p6 e6) * (12 * 16) :=
      Nat.mul_lt_mul_of_pos_right hgt (by decide)
    have h2 : ((∑ d ∈ c4.divisors, d) * powerSum p5 e5 * powerSum p6 e6) * (12 * 16) ≤
        ((∑ d ∈ c4.divisors, d) * 13 * 17) * (p5 ^ e5 * p6 ^ e6) := by
      have hL : ((∑ d ∈ c4.divisors, d) * powerSum p5 e5 * powerSum p6 e6) * (12 * 16) =
          (∑ d ∈ c4.divisors, d) * (powerSum p5 e5 * 12) * (powerSum p6 e6 * 16) := by ring
      have hR : ((∑ d ∈ c4.divisors, d) * 13 * 17) * (p5 ^ e5 * p6 ^ e6) =
          (∑ d ∈ c4.divisors, d) * (13 * p5 ^ e5) * (17 * p6 ^ e6) := by ring
      rw [hL, hR]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hc5) hc6
    have h3 : (384 * c4) * (p5 ^ e5 * p6 ^ e6) < (221 * ∑ d ∈ c4.divisors, d) * (p5 ^ e5 * p6 ^ e6) := by
      have hL2 : 2 * (c4 * p5 ^ e5 * p6 ^ e6) * (12 * 16) = (384 * c4) * (p5 ^ e5 * p6 ^ e6) := by ring
      have hR2 : ((∑ d ∈ c4.divisors, d) * 13 * 17) * (p5 ^ e5 * p6 ^ e6) =
          (221 * ∑ d ∈ c4.divisors, d) * (p5 ^ e5 * p6 ^ e6) := by ring
      rw [← hL2, ← hR2]
      exact lt_of_lt_of_le h1 h2
    have h4 := Nat.lt_of_mul_lt_mul_right h3
    omega
  have hcop5 : p5.Coprime c4 := by
    have hcop : ∀ a : ℕ, a.Prime → a < p5 → p5.Coprime a := fun a ha hlt =>
      (hp5.coprime_iff_not_dvd).mpr (fun hd => by have := (Nat.prime_dvd_prime_iff_eq hp5 ha).mp hd; omega)
    exact ((((hcop 3 (by decide) (by omega)).pow_right 1).mul_right
      ((hcop 5 (by decide) (by omega)).pow_right e2)).mul_right
      ((hcop p3 hp3 (by omega)).pow_right e3)).mul_right ((hcop p4 hp4 h45).pow_right e4)
  have hcov_m : ∀ k, k ≤ (∑ d ∈ m.properDivisors, d) - A → k ∉ M → IsSubsetSum m.properDivisors k := by
    have hm_comm : m = p5 ^ e5 * c4 := by dsimp only [m]; ring
    rw [hm_comm]
    exact properDivisors_covers_fresh_small hp5 (by omega) hcop5 hc4_pos hMlt hshift h3c4 h4A hp5_bd hcov_c4
  have hdense_m : ∀ x, 1 ≤ x → x ≤ m → ∃ d, d ∣ m ∧ d ≤ x ∧ x ≤ 5 * d := by
    have hp5_fac : ∀ p ∈ (p5 ^ e5).primeFactors, p ≤ 4 * c4 := by
      intro p hp
      have hp_eq : p = p5 := by
        have hmem := Nat.mem_primeFactors.mp hp
        exact (Nat.prime_dvd_prime_iff_eq hmem.1 hp5).mp (hmem.1.dvd_of_dvd_pow hmem.2.1)
      subst hp_eq
      exact hp5_le_c4
    exact dense_divisors_mul_gen (by omega) (by decide) (pow_pos hp5.pos e5) hp5_fac hdense_c4
  have hcop6 : m.Coprime p6 := by
    have hcop : ∀ a : ℕ, a.Prime → a < p6 → a.Coprime p6 := fun a ha hlt =>
      (ha.coprime_iff_not_dvd).mpr (fun hd => by have := (Nat.prime_dvd_prime_iff_eq ha hp6).mp hd; omega)
    exact (((((hcop 3 (by decide) (by omega)).pow_left 1).mul_left
      ((hcop 5 (by decide) (by omega)).pow_left e2)).mul_left
      ((hcop p3 hp3 (by omega)).pow_left e3)).mul_left
      ((hcop p4 hp4 (by omega)).pow_left e4)).mul_left ((hcop p5 hp5 h56).pow_left e5)
  have hm_odd : Odd m := by
    have h3 : Odd (3 ^ 1) := by decide
    have h5 : Odd (5 ^ e2) := Odd.pow (by decide)
    have h3' : Odd (p3 ^ e3) := Odd.pow (hp3.odd_of_ne_two (by omega))
    have h4' : Odd (p4 ^ e4) := Odd.pow (hp4.odd_of_ne_two (by omega))
    have h5' : Odd (p5 ^ e5) := Odd.pow (hp5.odd_of_ne_two (by omega))
    exact (((h3.mul h5).mul h3').mul h4').mul h5'
  have h4sigm : 4 ∣ ∑ d ∈ m.divisors, d := by
    have h := sigma_eq_prod_five (by decide) (by decide) hp3 hp4 hp5 (by decide) h53 h34 h45 (rfl : m = _)
    have h3 : powerSum 3 1 = 4 := by decide
    rw [h, h3]
    exact ⟨powerSum 5 e2 * powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5, by ring⟩
  have hn_eq : n = m * p6 ^ e6 := hn
  rw [hn_eq] at ha hdeltaM ⊢
  exact pseudoperfect_of_bridge_H1 hm_ge hA1 hA55 hMlt hp6 (by omega) hcop6 he6 hm_odd h4sigm
    ha hdef_m hdef_prev hcov_m hdense_m hdeltaM

/- Helper to scale a 4-prime base `3 * 5^e2_0 * p3^e3_0 * p4` up to `3 * 5^e2 * p3^e3 * p4^e4` -/
private lemma scale_four_base {p3 p4 e2_0 e3_0 e2 e3 e4 A R5 R3 R4 : ℕ} {M : List ℕ}
    (hp3 : p3.Prime) (hp4 : p4.Prime) (h53 : 5 < p3) (h34 : p3 < p4)
    (he2_0 : 1 ≤ e2_0) (he3_0 : 1 ≤ e3_0) (he2 : e2_0 ≤ e2) (he3 : e3_0 ≤ e3) (he4 : 1 ≤ e4)
    (hA1 : 1 ≤ A) (hMlt : ∀ x ∈ M, x < A)
    (hb_sp : 3 * A ≤ ∑ d ∈ (3 ^ 1 * 5 ^ e2_0 * p3 ^ e3_0 * p4 ^ 1).properDivisors, d)
    (hlo5 : e2_0 < e2 → R5 + 5 * A ≤ (∑ d ∈ (3 ^ 1 * 5 ^ e2_0 * p3 ^ e3_0 * p4 ^ 1).properDivisors, d) - A + 1)
    (hlo3 : R3 + p3 * A ≤ (∑ d ∈ (3 ^ 1 * 5 ^ e2_0 * p3 ^ e3_0 * p4 ^ 1).properDivisors, d) - A + 1)
    (hlo4 : R4 + p4 * A ≤ (∑ d ∈ (3 ^ 1 * 5 ^ e2_0 * p3 ^ e3_0 * p4 ^ 1).properDivisors, d) - A + 1)
    (hcrs5 : e2_0 < e2 → ∀ r < 5, ∃ s ≤ R5, s % 5 = r ∧ IsSubsetSum (3 * p3 * p4).divisors s)
    (hcrs3 : ∀ r < p3, ∃ s ≤ R3, s % p3 = r ∧ IsSubsetSum (3 * 5 * p4).divisors s)
    (hcrs4 : ∀ r < p4, ∃ s ≤ R4, s % p4 = r ∧ IsSubsetSum (3 * 5 * p3).divisors s)
    (hbase_cov : ∀ k, k ≤ (∑ d ∈ (3 ^ 1 * 5 ^ e2_0 * p3 ^ e3_0 * p4 ^ 1).properDivisors, d) - A →
      k ∉ M → IsSubsetSum (3 ^ 1 * 5 ^ e2_0 * p3 ^ e3_0 * p4 ^ 1).properDivisors k)
    (hbase_dense : ∀ x, 1 ≤ x → x ≤ 3 ^ 1 * 5 ^ e2_0 * p3 ^ e3_0 * p4 ^ 1 →
      ∃ d, d ∣ 3 ^ 1 * 5 ^ e2_0 * p3 ^ e3_0 * p4 ^ 1 ∧ d ≤ x ∧ x ≤ 3 * d) :
    (∀ k, k ≤ (∑ d ∈ (3 ^ 1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4).properDivisors, d) - A →
      k ∉ M → IsSubsetSum (3 ^ 1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4).properDivisors k) ∧
    (∀ x, 1 ≤ x → x ≤ 3 ^ 1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 →
      ∃ d, d ∣ 3 ^ 1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 ∧ d ≤ x ∧ x ≤ 4 * d) := by
  have hcop : ∀ a b : ℕ, a.Prime → b.Prime → a < b → a.Coprime b := fun a b ha hb hlt =>
    (ha.coprime_iff_not_dvd).mpr (fun hd => by have := (Nat.prime_dvd_prime_iff_eq ha hb).mp hd; omega)
  set b0 := 3 ^ 1 * 5 ^ e2_0 * p3 ^ e3_0 * p4 ^ 1
  have hb0_pos : 0 < b0 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide)
    (pow_pos (by decide) _)) (pow_pos hp3.pos _)) (pow_pos hp4.pos _)
  -- Step 1: scale e2_0 -> e2
  set b1 := 3 ^ 1 * 5 ^ e2 * p3 ^ e3_0 * p4 ^ 1
  have hb1_cov : ∀ k, k ≤ (∑ d ∈ b1.properDivisors, d) - A → k ∉ M → IsSubsetSum b1.properDivisors k := by
    by_cases he2_eq : e2 = e2_0
    · subst he2_eq; exact hbase_cov
    · have he2_lt : e2_0 < e2 := by omega
      set u5 := 3 ^ 1 * p3 ^ e3_0 * p4 ^ 1
      have hcop5 : (5 : ℕ).Coprime u5 :=
        (((hcop 3 5 (by decide) (by decide) (by decide)).symm.pow_right 1).mul_right
          ((hcop 5 p3 (by decide) hp3 h53).pow_right e3_0)).mul_right
          ((hcop 5 p4 (by decide) hp4 (by omega)).pow_right 1)
      have hu5_dvd : 3 * p3 * p4 ∣ u5 := by
        obtain ⟨k, hk⟩ := pow_dvd_pow p3 he3_0
        refine ⟨k, ?_⟩; dsimp only [u5]; rw [pow_one, pow_one, hk]; ring
      have hu5_pos : 2 ≤ u5 := by
        have : 1 ≤ p3 ^ e3_0 := Nat.one_le_pow _ _ hp3.pos
        dsimp only [u5]; nlinarith [hp4.two_le]
      have heq0 : 5 ^ e2_0 * u5 = b0 := by dsimp only [b0, u5]; ring
      have heq1 : 5 ^ e2 * u5 = b1 := by dsimp only [b1, u5]; ring
      rw [← heq1]
      exact properDivisors_covers_crs_pow (by decide) (by decide) he2_0 he2 hcop5 hu5_pos hMlt
        (by rw [heq0]; exact hlo5 he2_lt) (by rw [heq0]; exact hb_sp)
        (crs_mono_dvd hu5_dvd (by omega) (hcrs5 he2_lt))
        (by rw [heq0]; exact hbase_cov)
  have hb1_sp : ∑ d ∈ b0.properDivisors, d ≤ ∑ d ∈ b1.properDivisors, d := by
    have heq : b1 = b0 * 5 ^ (e2 - e2_0) := by
      have h1 : 5 ^ e2 = 5 ^ e2_0 * 5 ^ (e2 - e2_0) := by rw [← pow_add, Nat.add_sub_of_le he2]
      dsimp only [b1, b0]; rw [h1]; ring
    rw [heq]; exact sum_properDivisors_mono_mul hb0_pos (Nat.one_le_pow _ _ (by decide))
  -- Step 2: scale e3_0 -> e3
  set b2 := 3 ^ 1 * 5 ^ e2 * p3 ^ e3 * p4 ^ 1
  have hb2_cov : ∀ k, k ≤ (∑ d ∈ b2.properDivisors, d) - A → k ∉ M → IsSubsetSum b2.properDivisors k := by
    set u3 := 3 ^ 1 * 5 ^ e2 * p4 ^ 1
    have hcop3 : p3.Coprime u3 :=
      (((hcop 3 p3 (by decide) hp3 (by omega)).symm.pow_right 1).mul_right
        ((hcop 5 p3 (by decide) hp3 h53).symm.pow_right e2)).mul_right
        ((hcop p3 p4 hp3 hp4 h34).pow_right 1)
    have hu3_dvd : 3 * 5 * p4 ∣ u3 := by
      obtain ⟨k, hk⟩ := pow_dvd_pow 5 (le_trans he2_0 he2)
      refine ⟨k, ?_⟩; dsimp only [u3]; rw [pow_one, pow_one, hk]; ring
    have hu3_pos : 2 ≤ u3 := by
      have : 1 ≤ 5 ^ e2 := Nat.one_le_pow _ _ (by decide)
      dsimp only [u3]; nlinarith [hp4.two_le]
    have heq1 : p3 ^ e3_0 * u3 = b1 := by dsimp only [b1, u3]; ring
    have heq2 : p3 ^ e3 * u3 = b2 := by dsimp only [b2, u3]; ring
    rw [← heq2]
    exact properDivisors_covers_crs_pow hp3 (by omega) he3_0 he3 hcop3 hu3_pos hMlt
      (by rw [heq1]; omega) (by rw [heq1]; omega)
      (crs_mono_dvd hu3_dvd (by omega) hcrs3)
      (by rw [heq1]; exact hb1_cov)
  have hb2_sp : ∑ d ∈ b0.properDivisors, d ≤ ∑ d ∈ b2.properDivisors, d := by
    have heq : b2 = b0 * (5 ^ (e2 - e2_0) * p3 ^ (e3 - e3_0)) := by
      have h1 : 5 ^ e2 = 5 ^ e2_0 * 5 ^ (e2 - e2_0) := by rw [← pow_add, Nat.add_sub_of_le he2]
      have h2 : p3 ^ e3 = p3 ^ e3_0 * p3 ^ (e3 - e3_0) := by rw [← pow_add, Nat.add_sub_of_le he3]
      dsimp only [b2, b0]; rw [h1, h2]; ring
    rw [heq]
    exact sum_properDivisors_mono_mul hb0_pos
      (Nat.mul_pos (pow_pos (by decide) _) (pow_pos hp3.pos _))
  -- Step 3: scale 1 -> e4
  set b3 := 3 ^ 1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4
  have hb3_cov : ∀ k, k ≤ (∑ d ∈ b3.properDivisors, d) - A → k ∉ M → IsSubsetSum b3.properDivisors k := by
    set u4 := 3 ^ 1 * 5 ^ e2 * p3 ^ e3
    have hcop4 : p4.Coprime u4 :=
      (((hcop 3 p4 (by decide) hp4 (by omega)).symm.pow_right 1).mul_right
        ((hcop 5 p4 (by decide) hp4 (by omega)).symm.pow_right e2)).mul_right
        ((hcop p3 p4 hp3 hp4 h34).symm.pow_right e3)
    have hu4_dvd : 3 * 5 * p3 ∣ u4 := by
      obtain ⟨k1, hk1⟩ := pow_dvd_pow 5 (le_trans he2_0 he2)
      obtain ⟨k2, hk2⟩ := pow_dvd_pow p3 (le_trans he3_0 he3)
      refine ⟨k1 * k2, ?_⟩; dsimp only [u4]; rw [pow_one, hk1, hk2]; ring
    have hu4_pos : 2 ≤ u4 := by
      have : 1 ≤ 5 ^ e2 := Nat.one_le_pow _ _ (by decide)
      have : 1 ≤ p3 ^ e3 := Nat.one_le_pow _ _ hp3.pos
      dsimp only [u4]; nlinarith
    have heq2 : p4 ^ 1 * u4 = b2 := by dsimp only [b2, u4]; ring
    have heq3 : p4 ^ e4 * u4 = b3 := by dsimp only [b3, u4]; ring
    rw [← heq3]
    exact properDivisors_covers_crs_pow hp4 (by omega) le_rfl he4 hcop4 hu4_pos hMlt
      (by rw [heq2]; omega) (by rw [heq2]; omega)
      (crs_mono_dvd hu4_dvd (by omega) hcrs4)
      (by rw [heq2]; exact hb2_cov)
  -- Step 4: dense divisors <= 4 on b3 = b0 * K
  have hb3_dense : ∀ x, 1 ≤ x → x ≤ b3 → ∃ d, d ∣ b3 ∧ d ≤ x ∧ x ≤ 4 * d := by
    set K := 5 ^ (e2 - e2_0) * p3 ^ (e3 - e3_0) * p4 ^ (e4 - 1)
    have heq : b3 = b0 * K := by
      have h1 : 5 ^ e2 = 5 ^ e2_0 * 5 ^ (e2 - e2_0) := by rw [← pow_add, Nat.add_sub_of_le he2]
      have h2 : p3 ^ e3 = p3 ^ e3_0 * p3 ^ (e3 - e3_0) := by rw [← pow_add, Nat.add_sub_of_le he3]
      have h3 : p4 ^ e4 = p4 ^ 1 * p4 ^ (e4 - 1) := by rw [← pow_add, Nat.add_sub_of_le he4]
      dsimp only [b3, b0, K]; rw [h1, h2, h3]; ring
    have hKpos : 0 < K := Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) _) (pow_pos hp3.pos _))
      (pow_pos hp4.pos _)
    have hKfac : ∀ p ∈ K.primeFactors, p ≤ 3 * b0 := by
      intro p hp
      have hmem := Nat.mem_primeFactors.mp hp
      have hdvd : p ∣ 5 ^ (e2 - e2_0) * p3 ^ (e3 - e3_0) * p4 ^ (e4 - 1) := hmem.2.1
      have hcases : p = 5 ∨ p = p3 ∨ p = p4 := by
        rcases hmem.1.dvd_mul.mp hdvd with h12 | h3
        · rcases hmem.1.dvd_mul.mp h12 with h1 | h2
          · left; exact (Nat.prime_dvd_prime_iff_eq hmem.1 (by decide)).mp (hmem.1.dvd_of_dvd_pow h1)
          · right; left; exact (Nat.prime_dvd_prime_iff_eq hmem.1 hp3).mp (hmem.1.dvd_of_dvd_pow h2)
        · right; right; exact (Nat.prime_dvd_prime_iff_eq hmem.1 hp4).mp (hmem.1.dvd_of_dvd_pow h3)
      have hb0_ge : p4 ≤ b0 := by
        have h1 : 1 ≤ 3 ^ 1 * 5 ^ e2_0 * p3 ^ e3_0 :=
          Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) _)) (pow_pos hp3.pos _)
        dsimp only [b0]; rw [pow_one]; nlinarith
      rcases hcases with rfl | rfl | rfl <;> omega
    rw [heq]
    exact dense_divisors_mul_gen (by omega) (by decide) hKpos hKfac hbase_dense
  exact ⟨hb3_cov, hb3_dense⟩

/- Helper to scale a 3-prime base `3 * 5^2 * p3` (525 or 825) up to `3 * 5^e2 * p3^e3 * p4^e4` -/
private lemma scale_three_base {p3 p4 e2 e3 e4 A R5 R3 : ℕ} {M : List ℕ}
    (hp3 : p3.Prime) (hp4 : p4.Prime) (h53 : 5 < p3) (h34 : p3 < p4)
    (he2 : 2 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hA1 : 1 ≤ A) (hMlt : ∀ x ∈ M, x < A)
    (hshift : ∀ t ∈ M, ∃ j ∈ List.range 2, 1 ≤ j ∧ j ≤ t ∧ t - j ∉ M)
    (hb_sp : 4 * A ≤ ∑ d ∈ (3 ^ 1 * 5 ^ 2 * p3 ^ 1).properDivisors, d)
    (hlo5 : R5 + 5 * A ≤ (∑ d ∈ (3 ^ 1 * 5 ^ 2 * p3 ^ 1).properDivisors, d) - A + 1)
    (hlo3 : R3 + p3 * A ≤ (∑ d ∈ (3 ^ 1 * 5 ^ 2 * p3 ^ 1).properDivisors, d) - A + 1)
    (hp4_swallow : 2 * p4 ≤ (∑ d ∈ (3 ^ 1 * 5 ^ 2 * p3 ^ 1).properDivisors, d) - 2 * A + 1)
    (hp4_le_b : p4 ≤ 3 * (3 ^ 1 * 5 ^ 2 * p3 ^ 1))
    (hcrs5 : ∀ r < 5, ∃ s ≤ R5, s % 5 = r ∧ IsSubsetSum (3 * p3).divisors s)
    (hcrs3 : ∀ r < p3, ∃ s ≤ R3, s % p3 = r ∧ IsSubsetSum (3 * 5 ^ 2).divisors s)
    (hbase_cov : ∀ k, k ≤ (∑ d ∈ (3 ^ 1 * 5 ^ 2 * p3 ^ 1).properDivisors, d) - A →
      k ∉ M → IsSubsetSum (3 ^ 1 * 5 ^ 2 * p3 ^ 1).properDivisors k)
    (hbase_dense : ∀ x, 1 ≤ x → x ≤ 3 ^ 1 * 5 ^ 2 * p3 ^ 1 →
      ∃ d, d ∣ 3 ^ 1 * 5 ^ 2 * p3 ^ 1 ∧ d ≤ x ∧ x ≤ 3 * d) :
    (∀ k, k ≤ (∑ d ∈ (3 ^ 1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4).properDivisors, d) - A →
      k ∉ M → IsSubsetSum (3 ^ 1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4).properDivisors k) ∧
    (∀ x, 1 ≤ x → x ≤ 3 ^ 1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 →
      ∃ d, d ∣ 3 ^ 1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 ∧ d ≤ x ∧ x ≤ 4 * d) := by
  have hcop : ∀ a b : ℕ, a.Prime → b.Prime → a < b → a.Coprime b := fun a b ha hb hlt =>
    (ha.coprime_iff_not_dvd).mpr (fun hd => by have := (Nat.prime_dvd_prime_iff_eq ha hb).mp hd; omega)
  set b0 := 3 ^ 1 * 5 ^ 2 * p3 ^ 1
  have hb0_pos : 0 < b0 := Nat.mul_pos (by decide) (pow_pos hp3.pos 1)
  -- Step 1: scale 5^2 -> 5^e2
  set b1 := 3 ^ 1 * 5 ^ e2 * p3 ^ 1
  have hb1_cov : ∀ k, k ≤ (∑ d ∈ b1.properDivisors, d) - A → k ∉ M → IsSubsetSum b1.properDivisors k := by
    set u5 := 3 ^ 1 * p3 ^ 1
    have hcop5 : (5 : ℕ).Coprime u5 :=
      ((hcop 3 5 (by decide) (by decide) (by decide)).symm.pow_right 1).mul_right
        ((hcop 5 p3 (by decide) hp3 h53).pow_right 1)
    have heq0 : 5 ^ 2 * u5 = b0 := by dsimp only [b0, u5]; ring
    have heq1 : 5 ^ e2 * u5 = b1 := by dsimp only [b1, u5]; ring
    have hu5_eq : u5 = 3 * p3 := by dsimp only [u5]; ring
    rw [← heq1]
    exact properDivisors_covers_crs_pow (by decide) (by decide) (by decide) he2 hcop5
      (by rw [hu5_eq]; omega) hMlt (by rw [heq0]; exact hlo5) (by rw [heq0]; omega)
      (by rw [hu5_eq]; exact hcrs5) (by rw [heq0]; exact hbase_cov)
  have hb1_sp : ∑ d ∈ b0.properDivisors, d ≤ ∑ d ∈ b1.properDivisors, d := by
    have heq : b1 = b0 * 5 ^ (e2 - 2) := by
      have h1 : 5 ^ e2 = 5 ^ 2 * 5 ^ (e2 - 2) := by rw [← pow_add, Nat.add_sub_of_le he2]
      dsimp only [b1, b0]; rw [h1]; ring
    rw [heq]; exact sum_properDivisors_mono_mul hb0_pos (Nat.one_le_pow _ _ (by decide))
  -- Step 2: scale p3^1 -> p3^e3
  set b2 := 3 ^ 1 * 5 ^ e2 * p3 ^ e3
  have hb2_cov : ∀ k, k ≤ (∑ d ∈ b2.properDivisors, d) - A → k ∉ M → IsSubsetSum b2.properDivisors k := by
    set u3 := 3 ^ 1 * 5 ^ e2
    have hcop3 : p3.Coprime u3 :=
      ((hcop 3 p3 (by decide) hp3 (by omega)).symm.pow_right 1).mul_right
        ((hcop 5 p3 (by decide) hp3 h53).symm.pow_right e2)
    have hu3_dvd : 3 * 5 ^ 2 ∣ u3 := by
      obtain ⟨k, hk⟩ := pow_dvd_pow 5 he2
      refine ⟨k, ?_⟩; dsimp only [u3]; rw [pow_one, hk]; ring
    have hu3_pos : 2 ≤ u3 := by
      have : 1 ≤ 5 ^ e2 := Nat.one_le_pow _ _ (by decide)
      dsimp only [u3]; omega
    have heq1 : p3 ^ 1 * u3 = b1 := by dsimp only [b1, u3]; ring
    have heq2 : p3 ^ e3 * u3 = b2 := by dsimp only [b2, u3]; ring
    rw [← heq2]
    exact properDivisors_covers_crs_pow hp3 (by omega) le_rfl he3 hcop3 hu3_pos hMlt
      (by rw [heq1]; omega) (by rw [heq1]; omega)
      (crs_mono_dvd hu3_dvd (by omega) hcrs3)
      (by rw [heq1]; exact hb1_cov)
  have hb2_sp : ∑ d ∈ b0.properDivisors, d ≤ ∑ d ∈ b2.properDivisors, d := by
    have heq : b2 = b0 * (5 ^ (e2 - 2) * p3 ^ (e3 - 1)) := by
      have h1 : 5 ^ e2 = 5 ^ 2 * 5 ^ (e2 - 2) := by rw [← pow_add, Nat.add_sub_of_le he2]
      have h2 : p3 ^ e3 = p3 ^ 1 * p3 ^ (e3 - 1) := by rw [← pow_add, Nat.add_sub_of_le he3]
      dsimp only [b2, b0]; rw [h1, h2]; ring
    rw [heq]
    exact sum_properDivisors_mono_mul hb0_pos
      (Nat.mul_pos (pow_pos (by decide) _) (pow_pos hp3.pos _))
  -- Step 3: fresh prime p4^e4 on b2
  set b3 := 3 ^ 1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4
  have hb3_cov : ∀ k, k ≤ (∑ d ∈ b3.properDivisors, d) - A → k ∉ M → IsSubsetSum b3.properDivisors k := by
    have hcop4 : p4.Coprime b2 :=
      (((hcop 3 p4 (by decide) hp4 (by omega)).symm.pow_right 1).mul_right
        ((hcop 5 p4 (by decide) hp4 (by omega)).symm.pow_right e2)).mul_right
        ((hcop p3 p4 hp3 hp4 h34).symm.pow_right e3)
    have hb2_pos : 0 < b2 := Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) _)) (pow_pos hp3.pos _)
    have h3b2 : 3 * b2 ≤ 2 * ∑ d ∈ b2.divisors, d := by
      have hcop12 : (3 ^ 1).Coprime (5 ^ e2) := (hcop 3 5 (by decide) (by decide) (by decide)).pow _ _
      have hcop12_3 : (3 ^ 1 * 5 ^ e2).Coprime (p3 ^ e3) :=
        ((hcop 3 p3 (by decide) hp3 (by omega)).pow _ _).mul_left ((hcop 5 p3 (by decide) hp3 h53).pow _ _)
      have hsig : ∑ d ∈ b2.divisors, d = 4 * powerSum 5 e2 * powerSum p3 e3 := by
        dsimp only [b2]
        rw [hcop12_3.sum_divisors_mul, hcop12.sum_divisors_mul,
          ← powerSum_eq_sigma (by decide), ← powerSum_eq_sigma (by decide), ← powerSum_eq_sigma hp3]
        have h3 : powerSum 3 1 = 4 := by decide
        rw [h3]
      rw [hsig]
      have h5 : 6 * 5 ^ e2 ≤ 5 * powerSum 5 e2 := by
        have hmono := powerSum_ratio_mono (p := 5) (by decide) (by omega : 1 ≤ e2)
        have h1 : powerSum 5 1 = 6 := by decide
        rw [h1, pow_one] at hmono; linarith
      have h3' : p3 ^ e3 ≤ powerSum p3 e3 := by
        cases e3 with | zero => simp [powerSum] | succ j => simp only [powerSum]; omega
      have hmul := Nat.mul_le_mul h5 h3'
      dsimp only [b2]; nlinarith
    have heq3 : p4 ^ e4 * b2 = b3 := by dsimp only [b3, b2]; ring
    rw [← heq3]
    exact properDivisors_covers_fresh_small hp4 (by omega) hcop4 hb2_pos hMlt hshift h3b2
      (by omega) (by omega) hb2_cov
  -- Step 4: dense divisors <= 4 on b3 = b0 * K
  have hb3_dense : ∀ x, 1 ≤ x → x ≤ b3 → ∃ d, d ∣ b3 ∧ d ≤ x ∧ x ≤ 4 * d := by
    set K := 5 ^ (e2 - 2) * p3 ^ (e3 - 1) * p4 ^ e4
    have heq : b3 = b0 * K := by
      have h1 : 5 ^ e2 = 5 ^ 2 * 5 ^ (e2 - 2) := by rw [← pow_add, Nat.add_sub_of_le he2]
      have h2 : p3 ^ e3 = p3 ^ 1 * p3 ^ (e3 - 1) := by rw [← pow_add, Nat.add_sub_of_le he3]
      dsimp only [b3, b0, K]; rw [h1, h2]; ring
    have hKpos : 0 < K := Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) _) (pow_pos hp3.pos _))
      (pow_pos hp4.pos _)
    have hKfac : ∀ p ∈ K.primeFactors, p ≤ 3 * b0 := by
      intro p hp
      have hmem := Nat.mem_primeFactors.mp hp
      have hdvd : p ∣ 5 ^ (e2 - 2) * p3 ^ (e3 - 1) * p4 ^ e4 := hmem.2.1
      have hcases : p = 5 ∨ p = p3 ∨ p = p4 := by
        rcases hmem.1.dvd_mul.mp hdvd with h12 | h3
        · rcases hmem.1.dvd_mul.mp h12 with h1 | h2
          · left; exact (Nat.prime_dvd_prime_iff_eq hmem.1 (by decide)).mp (hmem.1.dvd_of_dvd_pow h1)
          · right; left; exact (Nat.prime_dvd_prime_iff_eq hmem.1 hp3).mp (hmem.1.dvd_of_dvd_pow h2)
        · right; right; exact (Nat.prime_dvd_prime_iff_eq hmem.1 hp4).mp (hmem.1.dvd_of_dvd_pow h3)
      rcases hcases with rfl | rfl | rfl
      · dsimp only [b0]; nlinarith [hp3.two_le]
      · dsimp only [b0]; nlinarith
      · exact hp4_le_b
    rw [heq]
    exact dense_divisors_mul_gen (by omega) (by decide) hKpos hKfac hbase_dense
  exact ⟨hb3_cov, hb3_dense⟩

private lemma sp_of_three {p3 e2 e3 : ℕ} (hp3 : p3.Prime) (h53 : 5 < p3) :
    ∑ d ∈ (3 ^ 1 * 5 ^ e2 * p3 ^ e3).properDivisors, d =
      4 * powerSum 5 e2 * powerSum p3 e3 - 3 ^ 1 * 5 ^ e2 * p3 ^ e3 := by
  have hcop : ∀ a b : ℕ, a.Prime → b.Prime → a < b → a.Coprime b := fun a b ha hb hlt =>
    (ha.coprime_iff_not_dvd).mpr (fun hd => by have := (Nat.prime_dvd_prime_iff_eq ha hb).mp hd; omega)
  have hc12 : (3 ^ 1).Coprime (5 ^ e2) := (hcop 3 5 (by decide) (by decide) (by decide)).pow _ _
  have hc12_3 : (3 ^ 1 * 5 ^ e2).Coprime (p3 ^ e3) :=
    ((hcop 3 p3 (by decide) hp3 (by omega)).pow _ _).mul_left ((hcop 5 p3 (by decide) hp3 h53).pow _ _)
  have hsig : ∑ d ∈ (3 ^ 1 * 5 ^ e2 * p3 ^ e3).divisors, d = 4 * powerSum 5 e2 * powerSum p3 e3 := by
    rw [hc12_3.sum_divisors_mul, hc12.sum_divisors_mul,
      ← powerSum_eq_sigma (by decide), ← powerSum_eq_sigma (by decide), ← powerSum_eq_sigma hp3]
    have h3 : powerSum 3 1 = 4 := by decide
    rw [h3]
  have hpd := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := 3 ^ 1 * 5 ^ e2 * p3 ^ e3)
  omega

private lemma sp_of_four {p3 p4 e2 e3 e4 : ℕ} (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h53 : 5 < p3) (h34 : p3 < p4) :
    ∑ d ∈ (3 ^ 1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4).properDivisors, d =
      4 * powerSum 5 e2 * powerSum p3 e3 * powerSum p4 e4 - 3 ^ 1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 := by
  have hsig := sigma_eq_prod_four (by decide) (by decide) hp3 hp4 (by decide) h53 h34
    (rfl : 3 ^ 1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 = _)
  have h3 : powerSum 3 1 = 4 := by decide
  rw [h3] at hsig
  have hpd := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := 3 ^ 1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4)
  omega

private lemma sp_525 : ∑ d ∈ (3 ^ 1 * 5 ^ 2 * 7 ^ 1).properDivisors, d = 467 := by
  rw [sp_of_three (by decide) (by decide)]; decide
private lemma sp_1155 : ∑ d ∈ (3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1).properDivisors, d = 1149 := by
  rw [sp_of_four (by decide) (by decide) (by decide) (by decide)]; decide
private lemma sp_1365 : ∑ d ∈ (3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 13 ^ 1).properDivisors, d = 1323 := by
  rw [sp_of_four (by decide) (by decide) (by decide) (by decide)]; decide
private lemma sp_1785 : ∑ d ∈ (3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 17 ^ 1).properDivisors, d = 1671 := by
  rw [sp_of_four (by decide) (by decide) (by decide) (by decide)]; decide
private lemma sp_1995 : ∑ d ∈ (3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 19 ^ 1).properDivisors, d = 1845 := by
  rw [sp_of_four (by decide) (by decide) (by decide) (by decide)]; decide
private lemma sp_2415 : ∑ d ∈ (3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 23 ^ 1).properDivisors, d = 2193 := by
  rw [sp_of_four (by decide) (by decide) (by decide) (by decide)]; decide
private lemma sp_3045 : ∑ d ∈ (3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 29 ^ 1).properDivisors, d = 2715 := by
  rw [sp_of_four (by decide) (by decide) (by decide) (by decide)]; decide
private lemma sp_3255 : ∑ d ∈ (3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 31 ^ 1).properDivisors, d = 2889 := by
  rw [sp_of_four (by decide) (by decide) (by decide) (by decide)]; decide
private lemma sp_27195 : ∑ d ∈ (3 ^ 1 * 5 ^ 1 * 7 ^ 2 * 37 ^ 1).properDivisors, d = 24789 := by
  rw [sp_of_four (by decide) (by decide) (by decide) (by decide)]; decide
private lemma sp_4305 : ∑ d ∈ (3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 41 ^ 1).properDivisors, d = 3759 := by
  rw [sp_of_four (by decide) (by decide) (by decide) (by decide)]; decide
private lemma sp_825 : ∑ d ∈ (3 ^ 1 * 5 ^ 2 * 11 ^ 1).properDivisors, d = 663 := by
  rw [sp_of_three (by decide) (by decide)]; decide
private lemma sp_2145 : ∑ d ∈ (3 ^ 1 * 5 ^ 1 * 11 ^ 1 * 13 ^ 1).properDivisors, d = 1887 := by
  rw [sp_of_four (by decide) (by decide) (by decide) (by decide)]; decide
private lemma sp_2805 : ∑ d ∈ (3 ^ 1 * 5 ^ 1 * 11 ^ 1 * 17 ^ 1).properDivisors, d = 2379 := by
  rw [sp_of_four (by decide) (by decide) (by decide) (by decide)]; decide
private lemma sp_3135 : ∑ d ∈ (3 ^ 1 * 5 ^ 1 * 11 ^ 1 * 19 ^ 1).properDivisors, d = 2625 := by
  rw [sp_of_four (by decide) (by decide) (by decide) (by decide)]; decide
private lemma sp_3315 : ∑ d ∈ (3 ^ 1 * 5 ^ 1 * 13 ^ 1 * 17 ^ 1).properDivisors, d = 2733 := by
  rw [sp_of_four (by decide) (by decide) (by decide) (by decide)]; decide
private lemma sp_16575 : ∑ d ∈ (3 ^ 1 * 5 ^ 2 * 13 ^ 1 * 17 ^ 1).properDivisors, d = 14673 := by
  rw [sp_of_four (by decide) (by decide) (by decide) (by decide)]; decide
private lemma sp_18525 : ∑ d ∈ (3 ^ 1 * 5 ^ 2 * 13 ^ 1 * 19 ^ 1).properDivisors, d = 16195 := by
  rw [sp_of_four (by decide) (by decide) (by decide) (by decide)]; decide
private lemma sp_22425 : ∑ d ∈ (3 ^ 1 * 5 ^ 2 * 13 ^ 1 * 23 ^ 1).properDivisors, d = 19239 := by
  rw [sp_of_four (by decide) (by decide) (by decide) (by decide)]; decide
private lemma sp_24225 : ∑ d ∈ (3 ^ 1 * 5 ^ 2 * 17 ^ 1 * 19 ^ 1).properDivisors, d = 20415 := by
  rw [sp_of_four (by decide) (by decide) (by decide) (by decide)]; decide

private lemma card_divisors_of_three {p3 e2 e3 : ℕ} (hp3 : p3.Prime) (h53 : 5 < p3) :
    (3 ^ 1 * 5 ^ e2 * p3 ^ e3).divisors.card = 2 * (e2 + 1) * (e3 + 1) := by
  have hcop : ∀ a b : ℕ, a.Prime → b.Prime → a < b → a.Coprime b := fun a b ha hb hlt =>
    (ha.coprime_iff_not_dvd).mpr (fun hd => by have := (Nat.prime_dvd_prime_iff_eq ha hb).mp hd; omega)
  have hc12 : (3 ^ 1).Coprime (5 ^ e2) := (hcop 3 5 (by decide) (by decide) (by decide)).pow _ _
  have hc12_3 : (3 ^ 1 * 5 ^ e2).Coprime (p3 ^ e3) :=
    ((hcop 3 p3 (by decide) hp3 (by omega)).pow _ _).mul_left ((hcop 5 p3 (by decide) hp3 h53).pow _ _)
  rw [hc12_3.card_divisors_mul, hc12.card_divisors_mul,
    Nat.divisors_prime_pow (by decide), Nat.divisors_prime_pow (by decide), Nat.divisors_prime_pow hp3]
  simp

private lemma card_divisors_of_four {p3 p4 e2 e3 e4 : ℕ} (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h53 : 5 < p3) (h34 : p3 < p4) :
    (3 ^ 1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4).divisors.card = 2 * (e2 + 1) * (e3 + 1) * (e4 + 1) := by
  have hcop : ∀ a b : ℕ, a.Prime → b.Prime → a < b → a.Coprime b := fun a b ha hb hlt =>
    (ha.coprime_iff_not_dvd).mpr (fun hd => by have := (Nat.prime_dvd_prime_iff_eq ha hb).mp hd; omega)
  have hc123_4 : (3 ^ 1 * 5 ^ e2 * p3 ^ e3).Coprime (p4 ^ e4) :=
    (((hcop 3 p4 (by decide) hp4 (by omega)).pow _ _).mul_left
      ((hcop 5 p4 (by decide) hp4 (by omega)).pow _ _)).mul_left ((hcop p3 p4 hp3 hp4 h34).pow _ _)
  rw [hc123_4.card_divisors_mul, card_divisors_of_three hp3 h53, Nat.divisors_prime_pow hp4]
  simp

/- Helper for p3 = 7, e2 = 1 cases (always 3 | sigma(n) since powerSum 5 1 = 6!) -/
private lemma solve_e2_1_jump {n p3 p4 p5 p6 e3_0 e3 e4 e5 e6 ndivs k A R3 R4 : ℕ}
    {M ds ds4 : List ℕ}
    (hn21 : n < 10 ^ 21) (ho : Odd n) (ha : n.Abundant) (hdef : ∀ d ∈ n.properDivisors, d.Deficient)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h53 : 5 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hp3_cases : p3 = 7 ∨ p3 = 11 ∨ p3 = 13 ∨ p3 = 17) (hp4_103 : p4 ≤ 103)
    (he3_0 : 1 ≤ e3_0) (he3 : e3_0 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hn : n = 3 ^ 1 * 5 ^ 1 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6)
    (hA23 : A ≤ 23)
    (hMgap : ∀ t ∈ M, 2 ≤ t ∧ t - 1 ∉ M ∧ t - 2 ∉ M)
    (hM_no612 : ∀ x ∈ M, x % 12 ≠ 6)
    (hcard : (3 ^ 1 * 5 ^ 1 * p3 ^ e3_0 * p4 ^ 1).divisors.card = ndivs)
    (hchkB : checkBaseDivList (3 ^ 1 * 5 ^ 1 * p3 ^ e3_0 * p4 ^ 1) ndivs k A M ds = true)
    (hcrs3 : ∀ r < p3, ∃ s ≤ R3, s % p3 = r ∧ IsSubsetSum (3 * 5 * p4).divisors s)
    (hchk4 : checkCRS (3 * 5 * p3) R4 p4 ds4 = true)
    (hsp_lo3 : R3 + p3 * A ≤ (∑ d ∈ (3 ^ 1 * 5 ^ 1 * p3 ^ e3_0 * p4 ^ 1).properDivisors, d) - A + 1)
    (hsp_lo4 : R4 + p4 * A ≤ (∑ d ∈ (3 ^ 1 * 5 ^ 1 * p3 ^ e3_0 * p4 ^ 1).properDivisors, d) - A + 1)
    (hsp_3A : 3 * A ≤ ∑ d ∈ (3 ^ 1 * 5 ^ 1 * p3 ^ e3_0 * p4 ^ 1).properDivisors, d) :
    n.Pseudoperfect := by
  have hb0_ne : 3 ^ 1 * 5 ^ 1 * p3 ^ e3_0 * p4 ^ 1 ≠ 0 :=
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by decide)) (pow_pos hp3.pos _))
      (pow_pos hp4.pos _)).ne'
  obtain ⟨hA1, hMlt, hbase_dense, hbase_cov⟩ := checkBaseDivList_sound hb0_ne hcard hchkB
  obtain ⟨hcov_c4, hdense_c4⟩ := scale_four_base (R5 := 0) hp3 hp4 h53 h34 le_rfl he3_0 le_rfl he3 he4
    hA1 hMlt hsp_3A (fun h => by omega) hsp_lo3 hsp_lo4 (fun h => by omega)
    hcrs3 (checkCRS_sound (by positivity) hchk4)
    hbase_cov hbase_dense
  have hdeltaM : (∑ d ∈ n.divisors, d) - 2 * n ∉ M := by
    have hsn_eq := sigma_eq_prod_six (by decide) (by decide) hp3 hp4 hp5 hp6 (by decide) h53 h34 h45 h56 hn
    have h12 : 12 ∣ ∑ d ∈ n.divisors, d := by
      rw [hsn_eq]
      have h3 : powerSum 3 1 = 4 := by decide
      have h5 : powerSum 5 1 = 6 := by decide
      rw [h3, h5]
      exact ⟨2 * powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5 * powerSum p6 e6, by ring⟩
    have h3n : 3 ∣ n := ⟨5 ^ 1 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6, by rw [hn]; ring⟩
    have hsn_gt : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
    have hmod12 : ((∑ d ∈ n.divisors, d) - 2 * n) % 12 = 6 := by
      obtain ⟨a, ha'⟩ := h3n
      obtain ⟨b, hb'⟩ := h12
      obtain ⟨c, hc'⟩ := ho
      omega
    intro hmem
    exact hM_no612 _ hmem hmod12
  exact finish_from_c4_jump hn21 ha hdef hp3 hp4 hp5 hp6 h53 h34 h45 h56 hp3_cases hp4_103
    le_rfl (le_trans he3_0 he3) he4 he5 he6 hn hA1 hA23 hMlt hMgap hcov_c4 hdense_c4 hdeltaM

/- Case p3 = 7 -/
private lemma solve_p3_7 {n p4 p5 p6 e2 e3 e4 e5 e6 : ℕ}
    (hn21 : n < 10 ^ 21) (ho : Odd n) (ha : n.Abundant) (hdef : ∀ d ∈ n.properDivisors, d.Deficient)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h74 : 7 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hn : n = 3 ^ 1 * 5 ^ e2 * 7 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) :
    n.Pseudoperfect := by
  have hp4_le103 : p4 ≤ 103 := by
    by_contra! hgt
    have hp4_107 : 107 ≤ p4 := next_prime_ge 104 107 hp4 (by omega) (by decide)
    have hp5_109 : 109 ≤ p5 := next_prime_ge 108 109 hp5 (by omega) (by decide)
    have hp6_113 : 113 ≤ p6 := next_prime_ge 110 113 hp6 (by omega) (by decide)
    have hbd := ceil_bound_six_e1 ha (by decide) hp4 hp5 hp6 (by decide) h74 h45 h56 hn
      (by decide) (le_refl 5) (by decide) (le_refl 7) (by decide) hp4_107 (by decide) hp5_109 (by decide) hp6_113
    omega
  by_cases he2_1 : e2 = 1
  · subst he2_1
    have hp4_le41 : p4 ≤ 41 := by
      by_contra! hgt
      have hp4_43 : 43 ≤ p4 := next_prime_ge 42 43 hp4 (by omega) (by decide)
      have hp5_47 : 47 ≤ p5 := next_prime_ge 44 47 hp5 (by omega) (by decide)
      have hp6_53 : 53 ≤ p6 := next_prime_ge 48 53 hp6 (by omega) (by decide)
      have hbd := ceil_bound_six_e1_e2 ha (by decide) hp4 hp5 hp6 (by decide) h74 h45 h56 hn
        (by decide) (le_refl 7) (by decide) hp4_43 (by decide) hp5_47 (by decide) hp6_53
      omega
    have hcrs7_gen : ∀ r < 7, ∃ s ≤ 9, s % 7 = r ∧ IsSubsetSum (3 * 5 * p4).divisors s :=
      crs_mono_dvd ⟨p4, by ring⟩ (by positivity) (checkCRS_sound (by decide) crs_15_7)
    have hp4_cases : p4 = 11 ∨ p4 = 13 ∨ p4 = 17 ∨ p4 = 19 ∨ p4 = 23 ∨ p4 = 29 ∨ p4 = 31 ∨ p4 = 37 ∨ p4 = 41 := by
      interval_cases p4
      all_goals first | (simp; done) | (exfalso; exact absurd hp4 (by decide))
    rcases hp4_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact solve_e2_1_jump hn21 ho ha hdef (by decide) hp4 hp5 hp6 (by decide) h74 h45 h56
        (Or.inl rfl) hp4_le103 le_rfl he3 he4 he5 he6 hn (by decide) (by decide) (by decide)
        (card_divisors_of_four (by decide) (by decide) (by decide) (by decide))
        base_1155 hcrs7_gen crs_105_11 (by rw [sp_1155]; decide)
        (by rw [sp_1155]; decide) (by rw [sp_1155]; decide)
    · exact solve_e2_1_jump hn21 ho ha hdef (by decide) hp4 hp5 hp6 (by decide) h74 h45 h56
        (Or.inl rfl) hp4_le103 le_rfl he3 he4 he5 he6 hn (by decide) (by decide) (by decide)
        (card_divisors_of_four (by decide) (by decide) (by decide) (by decide))
        base_1365 hcrs7_gen crs_105_13 (by rw [sp_1365]; decide)
        (by rw [sp_1365]; decide) (by rw [sp_1365]; decide)
    · exact solve_e2_1_jump hn21 ho ha hdef (by decide) hp4 hp5 hp6 (by decide) h74 h45 h56
        (Or.inl rfl) hp4_le103 le_rfl he3 he4 he5 he6 hn (by decide) (by decide) (by decide)
        (card_divisors_of_four (by decide) (by decide) (by decide) (by decide))
        base_1785 hcrs7_gen crs_105_17 (by rw [sp_1785]; decide)
        (by rw [sp_1785]; decide) (by rw [sp_1785]; decide)
    · exact solve_e2_1_jump hn21 ho ha hdef (by decide) hp4 hp5 hp6 (by decide) h74 h45 h56
        (Or.inl rfl) hp4_le103 le_rfl he3 he4 he5 he6 hn (by decide) (by decide) (by decide)
        (card_divisors_of_four (by decide) (by decide) (by decide) (by decide))
        base_1995 hcrs7_gen crs_105_19 (by rw [sp_1995]; decide)
        (by rw [sp_1995]; decide) (by rw [sp_1995]; decide)
    · exact solve_e2_1_jump hn21 ho ha hdef (by decide) hp4 hp5 hp6 (by decide) h74 h45 h56
        (Or.inl rfl) hp4_le103 le_rfl he3 he4 he5 he6 hn (by decide) (by decide) (by decide)
        (card_divisors_of_four (by decide) (by decide) (by decide) (by decide))
        base_2415 hcrs7_gen crs_105_23 (by rw [sp_2415]; decide)
        (by rw [sp_2415]; decide) (by rw [sp_2415]; decide)
    · exact solve_e2_1_jump hn21 ho ha hdef (by decide) hp4 hp5 hp6 (by decide) h74 h45 h56
        (Or.inl rfl) hp4_le103 le_rfl he3 he4 he5 he6 hn (by decide) (by decide) (by decide)
        (card_divisors_of_four (by decide) (by decide) (by decide) (by decide))
        base_3045 hcrs7_gen crs_105_29 (by rw [sp_3045]; decide)
        (by rw [sp_3045]; decide) (by rw [sp_3045]; decide)
    · exact solve_e2_1_jump hn21 ho ha hdef (by decide) hp4 hp5 hp6 (by decide) h74 h45 h56
        (Or.inl rfl) hp4_le103 le_rfl he3 he4 he5 he6 hn (by decide) (by decide) (by decide)
        (card_divisors_of_four (by decide) (by decide) (by decide) (by decide))
        base_3255 hcrs7_gen crs_105_31 (by rw [sp_3255]; decide)
        (by rw [sp_3255]; decide) (by rw [sp_3255]; decide)
    · have he3_ge2 : 2 ≤ e3 := by
        by_contra! hlt
        have he3_1 : e3 = 1 := by omega
        subst he3_1
        have hp5_41 : 41 ≤ p5 := next_prime_ge 38 41 hp5 (by omega) (by decide)
        have hp6_43 : 43 ≤ p6 := next_prime_ge 42 43 hp6 (by omega) (by decide)
        have hbd := ceil_bound_six_e1_e2_e3 ha hp4 hp5 hp6 h74 h45 h56 hn
          (by decide) (le_refl 37) (by decide) hp5_41 (by decide) hp6_43
        omega
      exact solve_e2_1_jump hn21 ho ha hdef (by decide) hp4 hp5 hp6 (by decide) h74 h45 h56
        (Or.inl rfl) hp4_le103 (by decide) he3_ge2 he4 he5 he6 hn (by decide) (by decide) (by decide)
        (card_divisors_of_four (by decide) (by decide) (by decide) (by decide))
        base_27195 hcrs7_gen crs_105_37 (by rw [sp_27195]; decide)
        (by rw [sp_27195]; decide) (by rw [sp_27195]; decide)
    · exact solve_e2_1_jump hn21 ho ha hdef (by decide) hp4 hp5 hp6 (by decide) h74 h45 h56
        (Or.inl rfl) hp4_le103 le_rfl he3 he4 he5 he6 hn (by decide) (by decide) (by decide)
        (card_divisors_of_four (by decide) (by decide) (by decide) (by decide))
        base_4305 hcrs7_gen crs_105_41 (by rw [sp_4305]; decide)
        (by rw [sp_4305]; decide) (by rw [sp_4305]; decide)
  · -- e2 >= 2: single universal base 525 = 3 * 5^2 * 7!
    have he2_ge2 : 2 ≤ e2 := by omega
    obtain ⟨hA1, hMlt, hbase_dense, hbase_cov⟩ :=
      checkBaseDivList_sound (b := 3 ^ 1 * 5 ^ 2 * 7 ^ 1) (by decide)
        (card_divisors_of_three (p3 := 7) (e2 := 2) (e3 := 1) (by decide) (by decide)) base_525
    obtain ⟨hcov_c4, hdense_c4⟩ := scale_three_base (by decide) hp4 (by decide) h74 he2_ge2 he3 he4
      hA1 hMlt (by decide) (by rw [sp_525]; decide) (by rw [sp_525]; decide) (by rw [sp_525]; decide)
      (by rw [sp_525]; omega) (by omega)
      (checkCRS_sound (by decide) crs_21_5)
      (crs_mono_dvd (by decide : 15 ∣ 3 * 5 ^ 2) (by decide) (checkCRS_sound (by decide) crs_15_7))
      hbase_cov hbase_dense
    have hdeltaM := delta_not_mem_M (M := [2, 14, 17]) hn21 ho ha hdef (by decide) hp4 hp5 hp6 (by decide) h74 h45 h56
      hp4_le103 he2 he3 he4 he5 he6 hn (by decide) (by decide) no3_chk_7
    exact finish_from_c4_jump hn21 ha hdef (by decide) hp4 hp5 hp6 (by decide) h74 h45 h56
      (Or.inl rfl) hp4_le103 he2 he3 he4 he5 he6 hn hA1 (by decide) hMlt (by decide)
      hcov_c4 hdense_c4 hdeltaM

/- Case p3 = 11 -/
private lemma solve_p3_11 {n p4 p5 p6 e2 e3 e4 e5 e6 : ℕ}
    (hn21 : n < 10 ^ 21) (ho : Odd n) (ha : n.Abundant) (hdef : ∀ d ∈ n.properDivisors, d.Deficient)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h114 : 11 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hn : n = 3 ^ 1 * 5 ^ e2 * 11 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) :
    n.Pseudoperfect := by
  have hp4_le29 : p4 ≤ 29 := by
    by_contra! hgt
    have hp4_31 : 31 ≤ p4 := next_prime_ge 30 31 hp4 (by omega) (by decide)
    have hp5_37 : 37 ≤ p5 := next_prime_ge 32 37 hp5 (by omega) (by decide)
    have hp6_41 : 41 ≤ p6 := next_prime_ge 38 41 hp6 (by omega) (by decide)
    have hbd := ceil_bound_six_e1 ha (by decide) hp4 hp5 hp6 (by decide) h114 h45 h56 hn
      (by decide) (le_refl 5) (by decide) (le_refl 11) (by decide) hp4_31 (by decide) hp5_37 (by decide) hp6_41
    omega
  by_cases he2_1 : e2 = 1
  · subst he2_1
    have hp4_le19 : p4 ≤ 19 := by
      by_contra! hgt
      have hp4_23 : 23 ≤ p4 := next_prime_ge 20 23 hp4 (by omega) (by decide)
      have hp5_29 : 29 ≤ p5 := next_prime_ge 24 29 hp5 (by omega) (by decide)
      have hp6_31 : 31 ≤ p6 := next_prime_ge 30 31 hp6 (by omega) (by decide)
      have hbd := ceil_bound_six_e1_e2 ha (by decide) hp4 hp5 hp6 (by decide) h114 h45 h56 hn
        (by decide) (le_refl 11) (by decide) hp4_23 (by decide) hp5_29 (by decide) hp6_31
      omega
    have hp4_cases : p4 = 13 ∨ p4 = 17 ∨ p4 = 19 := by
      interval_cases p4
      all_goals first | (simp; done) | (exfalso; exact absurd hp4 (by decide))
    rcases hp4_cases with rfl | rfl | rfl
    · exact solve_e2_1_jump hn21 ho ha hdef (by decide) hp4 hp5 hp6 (by decide) h114 h45 h56
        (Or.inr (Or.inl rfl)) (by omega) le_rfl he3 he4 he5 he6 hn (by decide) (by decide) (by decide)
        (card_divisors_of_four (by decide) (by decide) (by decide) (by decide))
        base_2145 (checkCRS_sound (by decide) crs_195_11) crs_165_13 (by rw [sp_2145]; decide)
        (by rw [sp_2145]; decide) (by rw [sp_2145]; decide)
    · exact solve_e2_1_jump hn21 ho ha hdef (by decide) hp4 hp5 hp6 (by decide) h114 h45 h56
        (Or.inr (Or.inl rfl)) (by omega) le_rfl he3 he4 he5 he6 hn (by decide) (by decide) (by decide)
        (card_divisors_of_four (by decide) (by decide) (by decide) (by decide))
        base_2805 (checkCRS_sound (by decide) crs_255_11) crs_165_17 (by rw [sp_2805]; decide)
        (by rw [sp_2805]; decide) (by rw [sp_2805]; decide)
    · exact solve_e2_1_jump hn21 ho ha hdef (by decide) hp4 hp5 hp6 (by decide) h114 h45 h56
        (Or.inr (Or.inl rfl)) (by omega) le_rfl he3 he4 he5 he6 hn (by decide) (by decide) (by decide)
        (card_divisors_of_four (by decide) (by decide) (by decide) (by decide))
        base_3135 (checkCRS_sound (by decide) crs_285_11) crs_165_19 (by rw [sp_3135]; decide)
        (by rw [sp_3135]; decide) (by rw [sp_3135]; decide)
  · have he2_ge2 : 2 ≤ e2 := by omega
    obtain ⟨hA1, hMlt, hbase_dense, hbase_cov⟩ :=
      checkBaseDivList_sound (b := 3 ^ 1 * 5 ^ 2 * 11 ^ 1) (by decide)
        (card_divisors_of_three (p3 := 11) (e2 := 2) (e3 := 1) (by decide) (by decide)) base_825
    obtain ⟨hcov_c4, hdense_c4⟩ := scale_three_base (by decide) hp4 (by decide) h114 he2_ge2 he3 he4
      hA1 hMlt (by decide) (by rw [sp_825]; decide) (by rw [sp_825]; decide) (by rw [sp_825]; decide)
      (by rw [sp_825]; omega) (by omega)
      (checkCRS_sound (by decide) crs_33_5)
      (checkCRS_sound (by decide) crs_75_11)
      hbase_cov hbase_dense
    have hdeltaM := delta_not_mem_M (M := [2, 7, 10, 13, 22]) hn21 ho ha hdef (by decide) hp4 hp5 hp6 (by decide) h114 h45 h56
      (by omega) he2 he3 he4 he5 he6 hn (by decide) (by decide) no3_chk_11
    exact finish_from_c4_jump hn21 ha hdef (by decide) hp4 hp5 hp6 (by decide) h114 h45 h56
      (Or.inr (Or.inl rfl)) (by omega) he2 he3 he4 he5 he6 hn hA1 (by decide) hMlt (by decide)
      hcov_c4 hdense_c4 hdeltaM

/- Case p3 = 13 -/
private lemma solve_p3_13 {n p4 p5 p6 e2 e3 e4 e5 e6 : ℕ}
    (hn21 : n < 10 ^ 21) (ho : Odd n) (ha : n.Abundant) (hdef : ∀ d ∈ n.properDivisors, d.Deficient)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h134 : 13 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hn : n = 3 ^ 1 * 5 ^ e2 * 13 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) :
    n.Pseudoperfect := by
  have hp4_le23 : p4 ≤ 23 := by
    by_contra! hgt
    have hp4_29 : 29 ≤ p4 := next_prime_ge 24 29 hp4 (by omega) (by decide)
    have hp5_31 : 31 ≤ p5 := next_prime_ge 30 31 hp5 (by omega) (by decide)
    have hp6_37 : 37 ≤ p6 := next_prime_ge 32 37 hp6 (by omega) (by decide)
    have hbd := ceil_bound_six_e1 ha (by decide) hp4 hp5 hp6 (by decide) h134 h45 h56 hn
      (by decide) (le_refl 5) (by decide) (le_refl 13) (by decide) hp4_29 (by decide) hp5_31 (by decide) hp6_37
    omega
  have hp5_le43 : p5 ≤ 43 := by
    by_contra! hgt
    have hp4_17 : 17 ≤ p4 := next_prime_ge 14 17 hp4 (by omega) (by decide)
    have hp5_47 : 47 ≤ p5 := next_prime_ge 44 47 hp5 (by omega) (by decide)
    have hp6_53 : 53 ≤ p6 := next_prime_ge 48 53 hp6 (by omega) (by decide)
    have hbd := ceil_bound_six_e1 ha (by decide) hp4 hp5 hp6 (by decide) h134 h45 h56 hn
      (by decide) (le_refl 5) (by decide) (le_refl 13) (by decide) hp4_17 (by decide) hp5_47 (by decide) hp6_53
    omega
  have hp4_cases : p4 = 17 ∨ p4 = 19 ∨ p4 = 23 := by
    interval_cases p4
    all_goals first | (simp; done) | (exfalso; exact absurd hp4 (by decide))
  by_cases he2_1 : e2 = 1
  · subst he2_1
    have hp4_17 : p4 = 17 := by
      rcases hp4_cases with rfl | rfl | rfl
      · rfl
      · exfalso
        have hp5_23 : 23 ≤ p5 := next_prime_ge 20 23 hp5 (by omega) (by decide)
        have hp6_29 : 29 ≤ p6 := next_prime_ge 24 29 hp6 (by omega) (by decide)
        have hbd := ceil_bound_six_e1_e2 ha (by decide) hp4 hp5 hp6 (by decide) h134 h45 h56 hn
          (by decide) (le_refl 13) (by decide) (le_refl 19) (by decide) hp5_23 (by decide) hp6_29
        omega
      · exfalso
        have hp5_29 : 29 ≤ p5 := next_prime_ge 24 29 hp5 (by omega) (by decide)
        have hp6_31 : 31 ≤ p6 := next_prime_ge 30 31 hp6 (by omega) (by decide)
        have hbd := ceil_bound_six_e1_e2 ha (by decide) hp4 hp5 hp6 (by decide) h134 h45 h56 hn
          (by decide) (le_refl 13) (by decide) (le_refl 23) (by decide) hp5_29 (by decide) hp6_31
        omega
    subst hp4_17
    obtain ⟨hA1, hMlt, hbase_dense, hbase_cov⟩ :=
      checkBaseDivList_sound (b := 3 ^ 1 * 5 ^ 1 * 13 ^ 1 * 17 ^ 1) (by decide)
        (card_divisors_of_four (p3 := 13) (p4 := 17) (e2 := 1) (e3 := 1) (e4 := 1) (by decide) (by decide) (by decide) (by decide))
        base_3315
    obtain ⟨hcov_c4, hdense_c4⟩ := scale_four_base (R5 := 0) (by decide) (by decide) (by decide) (by decide)
      le_rfl le_rfl le_rfl he3 he4 hA1 hMlt (by rw [sp_3315]; decide) (fun h => by omega)
      (by rw [sp_3315]; decide) (by rw [sp_3315]; decide) (fun h => by omega)
      (checkCRS_sound (by decide) crs_255_13) (checkCRS_sound (by decide) crs_195_17)
      hbase_cov hbase_dense
    have hsp_mono : ∑ d ∈ (3 ^ 1 * 5 ^ 1 * 13 ^ 1 * 17 ^ 1).properDivisors, d ≤
        ∑ d ∈ (3 ^ 1 * 5 ^ 1 * 13 ^ e3 * 17 ^ e4).properDivisors, d := by
      have heq : 3 ^ 1 * 5 ^ 1 * 13 ^ e3 * 17 ^ e4 =
          (3 ^ 1 * 5 ^ 1 * 13 ^ 1 * 17 ^ 1) * (13 ^ (e3 - 1) * 17 ^ (e4 - 1)) := by
        have h1 : 13 ^ e3 = 13 ^ 1 * 13 ^ (e3 - 1) := by rw [← pow_add, Nat.add_sub_of_le he3]
        have h2 : 17 ^ e4 = 17 ^ 1 * 17 ^ (e4 - 1) := by rw [← pow_add, Nat.add_sub_of_le he4]
        rw [h1, h2]; ring
      rw [heq]
      exact sum_properDivisors_mono_mul (by decide) (Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _))
    have hdeltaM := delta_not_mem_M (M := [2, 7, 10, 11, 12, 27]) hn21 ho ha hdef (by decide) (by decide) hp5 hp6
      (by decide) (by decide) h45 h56 (by decide) le_rfl he3 he4 he5 he6 hn (by decide) (by decide) no3_chk_13
    have hc4_ge : 3000 ≤ 3 ^ 1 * 5 ^ 1 * 13 ^ e3 * 17 ^ e4 := by
      have h1 : 13 ≤ 13 ^ e3 := le_self_pow₀ (by decide) (by omega)
      have h2 : 17 ≤ 17 ^ e4 := le_self_pow₀ (by decide) (by omega)
      nlinarith
    exact finish_from_c4_small (r := 3) ha hdef (by decide) (by decide) hp5 hp6
      (by decide) (by decide) h45 h56 le_rfl he3 he4 he5 he6 hn hA1 (by decide) hMlt (by decide)
      (by rw [sp_3315] at hsp_mono; omega) (by rw [sp_3315] at hsp_mono; omega) hc4_ge (by omega)
      hcov_c4 hdense_c4 hdeltaM
  · have he2_ge2 : 2 ≤ e2 := by omega
    rcases hp4_cases with rfl | rfl | rfl
    · obtain ⟨hA1, hMlt, hbase_dense, hbase_cov⟩ :=
        checkBaseDivList_sound (b := 3 ^ 1 * 5 ^ 2 * 13 ^ 1 * 17 ^ 1) (by decide)
          (card_divisors_of_four (p3 := 13) (p4 := 17) (e2 := 2) (e3 := 1) (e4 := 1) (by decide) (by decide) (by decide) (by decide))
          base_16575
      obtain ⟨hcov_c4, hdense_c4⟩ := scale_four_base (by decide) (by decide) (by decide) (by decide)
        (by decide) le_rfl he2_ge2 he3 he4 hA1 hMlt (by rw [sp_16575]; decide)
        (fun _ => by rw [sp_16575]; decide) (by rw [sp_16575]; decide) (by rw [sp_16575]; decide)
        (fun _ => checkCRS_sound (by decide) crs_663_5)
        (checkCRS_sound (by decide) crs_255_13) (checkCRS_sound (by decide) crs_195_17)
        hbase_cov hbase_dense
      have hsp_mono : ∑ d ∈ (3 ^ 1 * 5 ^ 2 * 13 ^ 1 * 17 ^ 1).properDivisors, d ≤
          ∑ d ∈ (3 ^ 1 * 5 ^ e2 * 13 ^ e3 * 17 ^ e4).properDivisors, d := by
        have heq : 3 ^ 1 * 5 ^ e2 * 13 ^ e3 * 17 ^ e4 =
            (3 ^ 1 * 5 ^ 2 * 13 ^ 1 * 17 ^ 1) * (5 ^ (e2 - 2) * 13 ^ (e3 - 1) * 17 ^ (e4 - 1)) := by
          have h1 : 5 ^ e2 = 5 ^ 2 * 5 ^ (e2 - 2) := by rw [← pow_add, Nat.add_sub_of_le he2_ge2]
          have h2 : 13 ^ e3 = 13 ^ 1 * 13 ^ (e3 - 1) := by rw [← pow_add, Nat.add_sub_of_le he3]
          have h3 : 17 ^ e4 = 17 ^ 1 * 17 ^ (e4 - 1) := by rw [← pow_add, Nat.add_sub_of_le he4]
          rw [h1, h2, h3]; ring
        rw [heq]
        exact sum_properDivisors_mono_mul (by decide)
          (Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _)) (pow_pos (by decide) _))
      have hdeltaM := delta_not_mem_M (M := [2, 7, 10, 11, 12, 27]) hn21 ho ha hdef (by decide) (by decide) hp5 hp6
        (by decide) (by decide) h45 h56 (by decide) he2 he3 he4 he5 he6 hn (by decide) (by decide) no3_chk_13
      have hc4_ge : 3000 ≤ 3 ^ 1 * 5 ^ e2 * 13 ^ e3 * 17 ^ e4 := by
        have h0 : 25 ≤ 5 ^ e2 := by calc 25 = 5 ^ 2 := by decide
          _ ≤ 5 ^ e2 := Nat.pow_le_pow_right (by decide) he2_ge2
        have h1 : 13 ≤ 13 ^ e3 := le_self_pow₀ (by decide) (by omega)
        have h2 : 17 ≤ 17 ^ e4 := le_self_pow₀ (by decide) (by omega)
        have hmul := Nat.mul_le_mul (Nat.mul_le_mul h0 h1) h2
        have heq : 3 ^ 1 * 5 ^ e2 * 13 ^ e3 * 17 ^ e4 = 3 * (5 ^ e2 * 13 ^ e3 * 17 ^ e4) := by ring
        omega
      exact finish_from_c4_small (r := 3) ha hdef (by decide) (by decide) hp5 hp6
        (by decide) (by decide) h45 h56 he2 he3 he4 he5 he6 hn hA1 (by decide) hMlt (by decide)
        (by rw [sp_16575] at hsp_mono; omega) (by rw [sp_16575] at hsp_mono; omega) hc4_ge (by omega)
        hcov_c4 hdense_c4 hdeltaM
    · obtain ⟨hA1, hMlt, hbase_dense, hbase_cov⟩ :=
        checkBaseDivList_sound (b := 3 ^ 1 * 5 ^ 2 * 13 ^ 1 * 19 ^ 1) (by decide)
          (card_divisors_of_four (p3 := 13) (p4 := 19) (e2 := 2) (e3 := 1) (e4 := 1) (by decide) (by decide) (by decide) (by decide))
          base_18525
      obtain ⟨hcov_c4, hdense_c4⟩ := scale_four_base (by decide) (by decide) (by decide) (by decide)
        (by decide) le_rfl he2_ge2 he3 he4 hA1 hMlt (by rw [sp_18525]; decide)
        (fun _ => by rw [sp_18525]; decide) (by rw [sp_18525]; decide) (by rw [sp_18525]; decide)
        (fun _ => checkCRS_sound (by decide) crs_741_5)
        (checkCRS_sound (by decide) crs_285_13) (checkCRS_sound (by decide) crs_195_19)
        hbase_cov hbase_dense
      have hsp_mono : ∑ d ∈ (3 ^ 1 * 5 ^ 2 * 13 ^ 1 * 19 ^ 1).properDivisors, d ≤
          ∑ d ∈ (3 ^ 1 * 5 ^ e2 * 13 ^ e3 * 19 ^ e4).properDivisors, d := by
        have heq : 3 ^ 1 * 5 ^ e2 * 13 ^ e3 * 19 ^ e4 =
            (3 ^ 1 * 5 ^ 2 * 13 ^ 1 * 19 ^ 1) * (5 ^ (e2 - 2) * 13 ^ (e3 - 1) * 19 ^ (e4 - 1)) := by
          have h1 : 5 ^ e2 = 5 ^ 2 * 5 ^ (e2 - 2) := by rw [← pow_add, Nat.add_sub_of_le he2_ge2]
          have h2 : 13 ^ e3 = 13 ^ 1 * 13 ^ (e3 - 1) := by rw [← pow_add, Nat.add_sub_of_le he3]
          have h3 : 19 ^ e4 = 19 ^ 1 * 19 ^ (e4 - 1) := by rw [← pow_add, Nat.add_sub_of_le he4]
          rw [h1, h2, h3]; ring
        rw [heq]
        exact sum_properDivisors_mono_mul (by decide)
          (Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _)) (pow_pos (by decide) _))
      have hdeltaM := delta_not_mem_M (M := [2, 7, 10, 11, 12]) hn21 ho ha hdef (by decide) (by decide) hp5 hp6
        (by decide) (by decide) h45 h56 (by decide) he2 he3 he4 he5 he6 hn (by decide) (by decide) no3_chk_13
      have hc4_ge : 3000 ≤ 3 ^ 1 * 5 ^ e2 * 13 ^ e3 * 19 ^ e4 := by
        have h0 : 25 ≤ 5 ^ e2 := by calc 25 = 5 ^ 2 := by decide
          _ ≤ 5 ^ e2 := Nat.pow_le_pow_right (by decide) he2_ge2
        have h1 : 13 ≤ 13 ^ e3 := le_self_pow₀ (by decide) (by omega)
        have h2 : 19 ≤ 19 ^ e4 := le_self_pow₀ (by decide) (by omega)
        have hmul := Nat.mul_le_mul (Nat.mul_le_mul h0 h1) h2
        have heq : 3 ^ 1 * 5 ^ e2 * 13 ^ e3 * 19 ^ e4 = 3 * (5 ^ e2 * 13 ^ e3 * 19 ^ e4) := by ring
        omega
      exact finish_from_c4_small (r := 3) ha hdef (by decide) (by decide) hp5 hp6
        (by decide) (by decide) h45 h56 he2 he3 he4 he5 he6 hn hA1 (by decide) hMlt (by decide)
        (by rw [sp_18525] at hsp_mono; omega) (by rw [sp_18525] at hsp_mono; omega) hc4_ge (by omega)
        hcov_c4 hdense_c4 hdeltaM
    · obtain ⟨hA1, hMlt, hbase_dense, hbase_cov⟩ :=
        checkBaseDivList_sound (b := 3 ^ 1 * 5 ^ 2 * 13 ^ 1 * 23 ^ 1) (by decide)
          (card_divisors_of_four (p3 := 13) (p4 := 23) (e2 := 2) (e3 := 1) (e4 := 1) (by decide) (by decide) (by decide) (by decide))
          base_22425
      obtain ⟨hcov_c4, hdense_c4⟩ := scale_four_base (by decide) (by decide) (by decide) (by decide)
        (by decide) le_rfl he2_ge2 he3 he4 hA1 hMlt (by rw [sp_22425]; decide)
        (fun _ => by rw [sp_22425]; decide) (by rw [sp_22425]; decide) (by rw [sp_22425]; decide)
        (fun _ => checkCRS_sound (by decide) crs_897_5)
        (checkCRS_sound (by decide) crs_345_13) (checkCRS_sound (by decide) crs_195_23)
        hbase_cov hbase_dense
      have hsp_mono : ∑ d ∈ (3 ^ 1 * 5 ^ 2 * 13 ^ 1 * 23 ^ 1).properDivisors, d ≤
          ∑ d ∈ (3 ^ 1 * 5 ^ e2 * 13 ^ e3 * 23 ^ e4).properDivisors, d := by
        have heq : 3 ^ 1 * 5 ^ e2 * 13 ^ e3 * 23 ^ e4 =
            (3 ^ 1 * 5 ^ 2 * 13 ^ 1 * 23 ^ 1) * (5 ^ (e2 - 2) * 13 ^ (e3 - 1) * 23 ^ (e4 - 1)) := by
          have h1 : 5 ^ e2 = 5 ^ 2 * 5 ^ (e2 - 2) := by rw [← pow_add, Nat.add_sub_of_le he2_ge2]
          have h2 : 13 ^ e3 = 13 ^ 1 * 13 ^ (e3 - 1) := by rw [← pow_add, Nat.add_sub_of_le he3]
          have h3 : 23 ^ e4 = 23 ^ 1 * 23 ^ (e4 - 1) := by rw [← pow_add, Nat.add_sub_of_le he4]
          rw [h1, h2, h3]; ring
        rw [heq]
        exact sum_properDivisors_mono_mul (by decide)
          (Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _)) (pow_pos (by decide) _))
      have hdeltaM := delta_not_mem_M (M := [2, 7, 10, 11, 12, 35, 50]) hn21 ho ha hdef (by decide) (by decide) hp5 hp6
        (by decide) (by decide) h45 h56 (by decide) he2 he3 he4 he5 he6 hn (by decide) (by decide) no3_chk_13
      have hc4_ge : 3000 ≤ 3 ^ 1 * 5 ^ e2 * 13 ^ e3 * 23 ^ e4 := by
        have h0 : 25 ≤ 5 ^ e2 := by calc 25 = 5 ^ 2 := by decide
          _ ≤ 5 ^ e2 := Nat.pow_le_pow_right (by decide) he2_ge2
        have h1 : 13 ≤ 13 ^ e3 := le_self_pow₀ (by decide) (by omega)
        have h2 : 23 ≤ 23 ^ e4 := le_self_pow₀ (by decide) (by omega)
        have hmul := Nat.mul_le_mul (Nat.mul_le_mul h0 h1) h2
        have heq : 3 ^ 1 * 5 ^ e2 * 13 ^ e3 * 23 ^ e4 = 3 * (5 ^ e2 * 13 ^ e3 * 23 ^ e4) := by ring
        omega
      exact finish_from_c4_small (r := 3) ha hdef (by decide) (by decide) hp5 hp6
        (by decide) (by decide) h45 h56 he2 he3 he4 he5 he6 hn hA1 (by decide) hMlt (by decide)
        (by rw [sp_22425] at hsp_mono; omega) (by rw [sp_22425] at hsp_mono; omega) hc4_ge (by omega)
        hcov_c4 hdense_c4 hdeltaM

/- Case p3 = 17 -/
private lemma solve_p3_17 {n p4 p5 p6 e2 e3 e4 e5 e6 : ℕ}
    (hn21 : n < 10 ^ 21) (ho : Odd n) (ha : n.Abundant) (hdef : ∀ d ∈ n.properDivisors, d.Deficient)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h174 : 17 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hn : n = 3 ^ 1 * 5 ^ e2 * 17 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) :
    n.Pseudoperfect := by
  have hp4_19 : p4 = 19 := by
    have hp4_le22 : p4 < 23 := by
      by_contra! hge
      have hp5_29 : 29 ≤ p5 := next_prime_ge 24 29 hp5 (by omega) (by decide)
      have hp6_31 : 31 ≤ p6 := next_prime_ge 30 31 hp6 (by omega) (by decide)
      have hbd := ceil_bound_six_e1 ha (by decide) hp4 hp5 hp6 (by decide) h174 h45 h56 hn
        (by decide) (le_refl 5) (by decide) (le_refl 17) (by decide) hge (by decide) hp5_29 (by decide) hp6_31
      omega
    interval_cases p4
    all_goals first | rfl | (exfalso; exact absurd hp4 (by decide))
  subst hp4_19
  have he2_ge2 : 2 ≤ e2 := by
    by_contra! hlt
    have he2_1 : e2 = 1 := by omega
    subst he2_1
    have hp5_23 : 23 ≤ p5 := next_prime_ge 20 23 hp5 (by omega) (by decide)
    have hp6_29 : 29 ≤ p6 := next_prime_ge 24 29 hp6 (by omega) (by decide)
    have hbd := ceil_bound_six_e1_e2 ha (by decide) hp4 hp5 hp6 (by decide) h174 h45 h56 hn
      (by decide) (le_refl 17) (by decide) (le_refl 19) (by decide) hp5_23 (by decide) hp6_29
    omega
  have hp5_le29 : p5 ≤ 29 := by
    by_contra! hgt
    have hp5_31 : 31 ≤ p5 := next_prime_ge 30 31 hp5 (by omega) (by decide)
    have hp6_37 : 37 ≤ p6 := next_prime_ge 32 37 hp6 (by omega) (by decide)
    have hbd := ceil_bound_six_e1 ha (by decide) hp4 hp5 hp6 (by decide) h174 h45 h56 hn
      (by decide) (le_refl 5) (by decide) (le_refl 17) (by decide) (le_refl 19) (by decide) hp5_31 (by decide) hp6_37
    omega
  obtain ⟨hA1, hMlt, hbase_dense, hbase_cov⟩ :=
    checkBaseDivList_sound (b := 3 ^ 1 * 5 ^ 2 * 17 ^ 1 * 19 ^ 1) (by decide)
      (card_divisors_of_four (p3 := 17) (p4 := 19) (e2 := 2) (e3 := 1) (e4 := 1) (by decide) (by decide) (by decide) (by decide))
      base_24225
  obtain ⟨hcov_c4, hdense_c4⟩ := scale_four_base (by decide) (by decide) (by decide) (by decide)
    (by decide) le_rfl he2_ge2 he3 he4 hA1 hMlt (by rw [sp_24225]; decide)
    (fun _ => by rw [sp_24225]; decide) (by rw [sp_24225]; decide) (by rw [sp_24225]; decide)
    (fun _ => checkCRS_sound (by decide) crs_969_5)
    (checkCRS_sound (by decide) crs_285_17) (checkCRS_sound (by decide) crs_255_19)
    hbase_cov hbase_dense
  have hsp_mono : ∑ d ∈ (3 ^ 1 * 5 ^ 2 * 17 ^ 1 * 19 ^ 1).properDivisors, d ≤
      ∑ d ∈ (3 ^ 1 * 5 ^ e2 * 17 ^ e3 * 19 ^ e4).properDivisors, d := by
    have heq : 3 ^ 1 * 5 ^ e2 * 17 ^ e3 * 19 ^ e4 =
        (3 ^ 1 * 5 ^ 2 * 17 ^ 1 * 19 ^ 1) * (5 ^ (e2 - 2) * 17 ^ (e3 - 1) * 19 ^ (e4 - 1)) := by
      have h1 : 5 ^ e2 = 5 ^ 2 * 5 ^ (e2 - 2) := by rw [← pow_add, Nat.add_sub_of_le he2_ge2]
      have h2 : 17 ^ e3 = 17 ^ 1 * 17 ^ (e3 - 1) := by rw [← pow_add, Nat.add_sub_of_le he3]
      have h3 : 19 ^ e4 = 19 ^ 1 * 19 ^ (e4 - 1) := by rw [← pow_add, Nat.add_sub_of_le he4]
      rw [h1, h2, h3]; ring
    rw [heq]
    exact sum_properDivisors_mono_mul (by decide)
      (Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _)) (pow_pos (by decide) _))
  have hdeltaM := delta_not_mem_M (M := [2, 7, 10, 11, 12, 13, 14]) hn21 ho ha hdef (by decide) (by decide) hp5 hp6
    (by decide) (by decide) h45 h56 (by decide) he2 he3 he4 he5 he6 hn (by decide) (by decide) no3_chk_17
  have hc4_ge : 3000 ≤ 3 ^ 1 * 5 ^ e2 * 17 ^ e3 * 19 ^ e4 := by
    have h0 : 25 ≤ 5 ^ e2 := by calc 25 = 5 ^ 2 := by decide
      _ ≤ 5 ^ e2 := Nat.pow_le_pow_right (by decide) he2_ge2
    have h1 : 17 ≤ 17 ^ e3 := le_self_pow₀ (by decide) (by omega)
    have h2 : 19 ≤ 19 ^ e4 := le_self_pow₀ (by decide) (by omega)
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul h0 h1) h2
    have heq : 3 ^ 1 * 5 ^ e2 * 17 ^ e3 * 19 ^ e4 = 3 * (5 ^ e2 * 17 ^ e3 * 19 ^ e4) := by ring
    omega
  exact finish_from_c4_small (r := 5) ha hdef (by decide) (by decide) hp5 hp6
    (by decide) (by decide) h45 h56 he2 he3 he4 he5 he6 hn hA1 (by decide) hMlt (by decide)
    (by rw [sp_24225] at hsp_mono; omega) (by rw [sp_24225] at hsp_mono; omega) hc4_ge (by omega)
    hcov_c4 hdense_c4 hdeltaM

end OMA.OddWeirdSixH1

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1.H1 := by
  intro n hn21 ho ha hdef hcard he3 hd5 hex
  obtain ⟨p3, p4, p5, p6, e2, e3, e4, e5, e6,
    hp3, hp4, hp5, hp6, h53, h34, h45, h56, he2, he3', he4, he5, he6, hn, hp3_cases⟩ :=
    OMA.OddWeirdSixH1.extract_six_primes ho ha hcard he3 hd5 hex
  rcases hp3_cases with rfl | rfl | rfl | rfl
  · exact OMA.OddWeirdSixH1.solve_p3_7 hn21 ho ha hdef hp4 hp5 hp6 h34 h45 h56 he2 he3' he4 he5 he6 hn
  · exact OMA.OddWeirdSixH1.solve_p3_11 hn21 ho ha hdef hp4 hp5 hp6 h34 h45 h56 he2 he3' he4 he5 he6 hn
  · exact OMA.OddWeirdSixH1.solve_p3_13 hn21 ho ha hdef hp4 hp5 hp6 h34 h45 h56 he2 he3' he4 he5 he6 hn
  · exact OMA.OddWeirdSixH1.solve_p3_17 hn21 ho ha hdef hp4 hp5 hp6 h34 h45 h56 he2 he3' he4 he5 he6 hn
