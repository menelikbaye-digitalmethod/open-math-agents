import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1

/-!
Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H1.R1.H2:
hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H1.R1.
Credit: @pankovpv
-/

namespace OMA.OddWeirdSixH2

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

private lemma powerSum_ratio_mono {p a b : ℕ} (hab : a ≤ b) :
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

private lemma sigma_eq_prod_two {c p1 p2 e1 e2 : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (h12 : p1 < p2)
    (hc : c = p1 ^ e1 * p2 ^ e2) :
    ∑ d ∈ c.divisors, d = powerSum p1 e1 * powerSum p2 e2 := by
  have hcop : (p1 ^ e1).Coprime (p2 ^ e2) :=
    ((hp1.coprime_iff_not_dvd).mpr (fun hd => by
      have := (Nat.prime_dvd_prime_iff_eq hp1 hp2).mp hd; omega)).pow _ _
  rw [hc, hcop.sum_divisors_mul, ← powerSum_eq_sigma hp1, ← powerSum_eq_sigma hp2]

private lemma sigma_eq_prod_three {c p1 p2 p3 e1 e2 e3 : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3)
    (hc : c = p1 ^ e1 * p2 ^ e2 * p3 ^ e3) :
    ∑ d ∈ c.divisors, d = powerSum p1 e1 * powerSum p2 e2 * powerSum p3 e3 := by
  have hcop : ∀ a b : ℕ, a.Prime → b.Prime → a < b → a.Coprime b := fun a b ha hb hlt =>
    (ha.coprime_iff_not_dvd).mpr (fun hd => by have := (Nat.prime_dvd_prime_iff_eq ha hb).mp hd; omega)
  have hc12_3 : (p1 ^ e1 * p2 ^ e2).Coprime (p3 ^ e3) :=
    ((hcop _ _ hp1 hp3 (by omega)).pow _ _).mul_left ((hcop _ _ hp2 hp3 h23).pow _ _)
  rw [hc, hc12_3.sum_divisors_mul, sigma_eq_prod_two hp1 hp2 h12 rfl, ← powerSum_eq_sigma hp3]

private lemma sigma_eq_prod_four {c p1 p2 p3 p4 e1 e2 e3 e4 : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (hc : c = p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) :
    ∑ d ∈ c.divisors, d =
      powerSum p1 e1 * powerSum p2 e2 * powerSum p3 e3 * powerSum p4 e4 := by
  have hcop : ∀ a b : ℕ, a.Prime → b.Prime → a < b → a.Coprime b := fun a b ha hb hlt =>
    (ha.coprime_iff_not_dvd).mpr (fun hd => by have := (Nat.prime_dvd_prime_iff_eq ha hb).mp hd; omega)
  have hc123_4 : (p1 ^ e1 * p2 ^ e2 * p3 ^ e3).Coprime (p4 ^ e4) :=
    (((hcop _ _ hp1 hp4 (by omega)).pow _ _).mul_left ((hcop _ _ hp2 hp4 (by omega)).pow _ _)).mul_left
      ((hcop _ _ hp3 hp4 h34).pow _ _)
  rw [hc, hc123_4.sum_divisors_mul, sigma_eq_prod_three hp1 hp2 hp3 h12 h23 rfl,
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

private lemma ceil_bound_six_gen {n p3 p4 p5 p6 e1 e2 e3 e4 e5 e6 b3 b4 b5 b6 : ℕ}
    (ha : n.Abundant)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h53 : 5 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hn : n = 3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6)
    (hb3 : 2 ≤ b3) (h3 : b3 ≤ p3)
    (hb4 : 2 ≤ b4) (h4 : b4 ≤ p4)
    (hb5 : 2 ≤ b5) (h5 : b5 ≤ p5)
    (hb6 : 2 ≤ b6) (h6 : b6 ≤ p6) :
    2 * 8 * (b3 - 1) * (b4 - 1) * (b5 - 1) * (b6 - 1) <
      15 * b3 * b4 * b5 * b6 := by
  have hgt : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
  rw [sigma_eq_prod_six (by decide) (by decide) hp3 hp4 hp5 hp6 (by decide) h53 h34 h45 h56 hn] at hgt
  have hDpos : 0 < 8 * (b3 - 1) * (b4 - 1) * (b5 - 1) * (b6 - 1) := by
    apply Nat.mul_pos; apply Nat.mul_pos; apply Nat.mul_pos; apply Nat.mul_pos
    all_goals omega
  have hmul := Nat.mul_lt_mul_of_pos_right hgt hDpos
  have hc1 := powerSum_step_le_ceil (p := 3) (b := 3) (e := e1) (by decide) le_rfl
  have hc2 := powerSum_step_le_ceil (p := 5) (b := 5) (e := e2) (by decide) le_rfl
  have hc3 := powerSum_step_le_ceil hb3 h3 (e := e3)
  have hc4 := powerSum_step_le_ceil hb4 h4 (e := e4)
  have hc5 := powerSum_step_le_ceil hb5 h5 (e := e5)
  have hc6 := powerSum_step_le_ceil hb6 h6 (e := e6)
  have hprod :
      (powerSum 3 e1 * powerSum 5 e2 * powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5 * powerSum p6 e6) *
        (8 * (b3 - 1) * (b4 - 1) * (b5 - 1) * (b6 - 1)) ≤
      (15 * b3 * b4 * b5 * b6) * (3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) := by
    have hL : (powerSum 3 e1 * powerSum 5 e2 * powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5 * powerSum p6 e6) *
        (8 * (b3 - 1) * (b4 - 1) * (b5 - 1) * (b6 - 1)) =
        (powerSum 3 e1 * 2) * (powerSum 5 e2 * 4) * (powerSum p3 e3 * (b3 - 1)) *
          (powerSum p4 e4 * (b4 - 1)) * (powerSum p5 e5 * (b5 - 1)) * (powerSum p6 e6 * (b6 - 1)) := by ring
    have hR : (15 * b3 * b4 * b5 * b6) * (3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) =
        (3 * 3 ^ e1) * (5 * 5 ^ e2) * (b3 * p3 ^ e3) * (b4 * p4 ^ e4) * (b5 * p5 ^ e5) * (b6 * p6 ^ e6) := by ring
    rw [hL, hR]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul hc1 hc2) hc3) hc4) hc5) hc6
  have hlt := lt_of_lt_of_le hmul hprod
  have hL2 : 2 * n * (8 * (b3 - 1) * (b4 - 1) * (b5 - 1) * (b6 - 1)) =
      (2 * 8 * (b3 - 1) * (b4 - 1) * (b5 - 1) * (b6 - 1)) *
        (3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) := by
    conv_lhs => rw [hn]
    ring
  rw [hL2] at hlt
  exact Nat.lt_of_mul_lt_mul_right hlt

private lemma ceil_bound_c3_tail {n c3 s3 p4 p5 p6 e4 e5 e6 b4 b5 b6 : ℕ}
    (ha : n.Abundant)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h45 : p4 < p5) (h56 : p5 < p6)
    (hcop : c3.Coprime (p4 ^ e4 * p5 ^ e5 * p6 ^ e6))
    (hs3 : ∑ d ∈ c3.divisors, d = s3)
    (hn : n = c3 * (p4 ^ e4 * p5 ^ e5 * p6 ^ e6))
    (hb4 : 2 ≤ b4) (h4 : b4 ≤ p4)
    (hb5 : 2 ≤ b5) (h5 : b5 ≤ p5)
    (hb6 : 2 ≤ b6) (h6 : b6 ≤ p6) :
    2 * c3 * (b4 - 1) * (b5 - 1) * (b6 - 1) < s3 * b4 * b5 * b6 := by
  have hgt : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
  have hsig_tail : ∑ d ∈ (p4 ^ e4 * p5 ^ e5 * p6 ^ e6).divisors, d =
      powerSum p4 e4 * powerSum p5 e5 * powerSum p6 e6 :=
    sigma_eq_prod_three hp4 hp5 hp6 h45 h56 rfl
  have hsn : ∑ d ∈ n.divisors, d = s3 * (powerSum p4 e4 * powerSum p5 e5 * powerSum p6 e6) := by
    rw [hn, hcop.sum_divisors_mul, hs3, hsig_tail]
  rw [hsn] at hgt
  have hDpos : 0 < (b4 - 1) * (b5 - 1) * (b6 - 1) := by
    apply Nat.mul_pos; apply Nat.mul_pos; all_goals omega
  have hmul := Nat.mul_lt_mul_of_pos_right hgt hDpos
  have hc4 := powerSum_step_le_ceil hb4 h4 (e := e4)
  have hc5 := powerSum_step_le_ceil hb5 h5 (e := e5)
  have hc6 := powerSum_step_le_ceil hb6 h6 (e := e6)
  have hprod :
      s3 * (powerSum p4 e4 * powerSum p5 e5 * powerSum p6 e6) * ((b4 - 1) * (b5 - 1) * (b6 - 1)) ≤
      (s3 * b4 * b5 * b6) * (p4 ^ e4 * p5 ^ e5 * p6 ^ e6) := by
    have hL : s3 * (powerSum p4 e4 * powerSum p5 e5 * powerSum p6 e6) * ((b4 - 1) * (b5 - 1) * (b6 - 1)) =
        s3 * (powerSum p4 e4 * (b4 - 1)) * (powerSum p5 e5 * (b5 - 1)) * (powerSum p6 e6 * (b6 - 1)) := by ring
    have hR : (s3 * b4 * b5 * b6) * (p4 ^ e4 * p5 ^ e5 * p6 ^ e6) =
        s3 * (b4 * p4 ^ e4) * (b5 * p5 ^ e5) * (b6 * p6 ^ e6) := by ring
    rw [hL, hR]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left s3 hc4) hc5) hc6
  have hlt := lt_of_lt_of_le hmul hprod
  have hL2 : 2 * n * ((b4 - 1) * (b5 - 1) * (b6 - 1)) =
      (2 * c3 * (b4 - 1) * (b5 - 1) * (b6 - 1)) * (p4 ^ e4 * p5 ^ e5 * p6 ^ e6) := by
    rw [hn]; ring
  rw [hL2] at hlt
  exact Nat.lt_of_mul_lt_mul_right hlt

private lemma ceil_bound_c4_tail {n c4 s4 p5 p6 e5 e6 b5 b6 : ℕ}
    (ha : n.Abundant)
    (hp5 : p5.Prime) (hp6 : p6.Prime) (h56 : p5 < p6)
    (hcop : c4.Coprime (p5 ^ e5 * p6 ^ e6))
    (hs4 : ∑ d ∈ c4.divisors, d = s4)
    (hn : n = c4 * (p5 ^ e5 * p6 ^ e6))
    (hb5 : 2 ≤ b5) (h5 : b5 ≤ p5)
    (hb6 : 2 ≤ b6) (h6 : b6 ≤ p6) :
    2 * c4 * (b5 - 1) * (b6 - 1) < s4 * b5 * b6 := by
  have hgt : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
  have hsig_tail : ∑ d ∈ (p5 ^ e5 * p6 ^ e6).divisors, d = powerSum p5 e5 * powerSum p6 e6 :=
    sigma_eq_prod_two hp5 hp6 h56 rfl
  have hsn : ∑ d ∈ n.divisors, d = s4 * (powerSum p5 e5 * powerSum p6 e6) := by
    rw [hn, hcop.sum_divisors_mul, hs4, hsig_tail]
  rw [hsn] at hgt
  have hDpos : 0 < (b5 - 1) * (b6 - 1) := Nat.mul_pos (by omega) (by omega)
  have hmul := Nat.mul_lt_mul_of_pos_right hgt hDpos
  have hc5 := powerSum_step_le_ceil hb5 h5 (e := e5)
  have hc6 := powerSum_step_le_ceil hb6 h6 (e := e6)
  have hprod :
      s4 * (powerSum p5 e5 * powerSum p6 e6) * ((b5 - 1) * (b6 - 1)) ≤
      (s4 * b5 * b6) * (p5 ^ e5 * p6 ^ e6) := by
    have hL : s4 * (powerSum p5 e5 * powerSum p6 e6) * ((b5 - 1) * (b6 - 1)) =
        s4 * (powerSum p5 e5 * (b5 - 1)) * (powerSum p6 e6 * (b6 - 1)) := by ring
    have hR : (s4 * b5 * b6) * (p5 ^ e5 * p6 ^ e6) =
        s4 * (b5 * p5 ^ e5) * (b6 * p6 ^ e6) := by ring
    rw [hL, hR]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left s4 hc5) hc6
  have hlt := lt_of_lt_of_le hmul hprod
  have hL2 : 2 * n * ((b5 - 1) * (b6 - 1)) =
      (2 * c4 * (b5 - 1) * (b6 - 1)) * (p5 ^ e5 * p6 ^ e6) := by
    rw [hn]; ring
  rw [hL2] at hlt
  exact Nat.lt_of_mul_lt_mul_right hlt

private lemma next_prime_ge {p : ℕ} (b c : ℕ) (hp : p.Prime) (hge : b ≤ p)
    (hnone : ∀ q, b ≤ q → q < c → ¬ q.Prime) : c ≤ p := by
  by_contra hlt
  exact hnone p hge (by omega) hp

private lemma odd_prime_step {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp3 : 3 ≤ p) (hlt : p < q) :
    p + 2 ≤ q := by
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hq_odd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
  omega

private lemma extract_six_primes_H2 {n : ℕ} (ho : Odd n) (ha : n.Abundant)
    (hcard : n.primeFactors.card = 6) (he3 : 2 ≤ n.factorization 3) (hd5 : 5 ∣ n) :
    ∃ p3 p4 p5 p6 e1 e2 e3 e4 e5 e6,
      p3.Prime ∧ p4.Prime ∧ p5.Prime ∧ p6.Prime ∧
      5 < p3 ∧ p3 < p4 ∧ p4 < p5 ∧ p5 < p6 ∧
      2 ≤ e1 ∧ 1 ≤ e2 ∧ 1 ≤ e3 ∧ 1 ≤ e4 ∧ 1 ≤ e5 ∧ 1 ≤ e6 ∧
      e1 = n.factorization 3 ∧
      n = 3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 ∧
      (p3 = 7 ∨ p3 ∈ [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]) := by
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
    have hq2_ne4 : q2 ≠ 4 := fun h4 => absurd (h4 ▸ hq2p) (by decide)
    rcases h5in with h | h | h | h | h | h <;> omega
  subst hq2_eq
  have hpf_eq : n.primeFactors = ({3, 5, q3, q4, q5, q6} : Finset ℕ) := by
    ext q; rw [hmem_pf]; simp
  have hneq : n = 3 ^ n.factorization 3 * 5 ^ n.factorization 5 * q3 ^ n.factorization q3 *
      q4 ^ n.factorization q4 * q5 ^ n.factorization q5 * q6 ^ n.factorization q6 := by
    have hprod := Nat.prod_primeFactors_pow_factorization hn0
    rw [hpf_eq] at hprod
    rw [Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
      Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
      Finset.prod_insert (by simp; omega), Finset.prod_singleton] at hprod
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
  have hq3_le58 : q3 ≤ 58 := by
    by_contra! hgt58
    by_cases h59 : q3 = 59
    · subst h59
      have hq4_61 : 61 ≤ q4 := next_prime_ge 60 61 hq4p (by omega) (by decide)
      have hq5_67 : 67 ≤ q5 := next_prime_ge 62 67 hq5p (by omega) (by decide)
      have hq6_71 : 71 ≤ q6 := next_prime_ge 68 71 hq6p (by omega) (by decide)
      have hbd := ceil_bound_six_gen ha hq3p hq4p hq5p hq6p hlt23 hlt34 hlt45 hlt56 hneq
        (by decide) le_rfl (by decide) hq4_61 (by decide) hq5_67 (by decide) hq6_71
      omega
    · have hq3_61 : 61 ≤ q3 := next_prime_ge 60 61 hq3p (by omega) (by decide)
      have hq4_63 : 63 ≤ q4 := by have := odd_prime_step hq3p hq4p (by omega) hlt34; omega
      have hq5_65 : 65 ≤ q5 := by have := odd_prime_step hq4p hq5p (by omega) hlt45; omega
      have hq6_67 : 67 ≤ q6 := by have := odd_prime_step hq5p hq6p (by omega) hlt56; omega
      have hbd := ceil_bound_six_gen ha hq3p hq4p hq5p hq6p hlt23 hlt34 hlt45 hlt56 hneq
        (by decide) hq3_61 (by decide) hq4_63 (by decide) hq5_65 (by decide) hq6_67
      omega
  have hq3_cases : q3 = 7 ∨ q3 ∈ [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53] := by
    interval_cases q3
    all_goals first | (simp; done) | (exfalso; exact absurd hq3p (by decide))
  exact ⟨q3, q4, q5, q6, n.factorization 3, n.factorization 5, n.factorization q3,
    n.factorization q4, n.factorization q5, n.factorization q6,
    hq3p, hq4p, hq5p, hq6p, hlt23, hlt34, hlt45, hlt56,
    he3, he2, he3', he4, he5, he6, rfl, hneq, hq3_cases⟩

/- ### Section 2: Subset sums, divisor density, scaling, and bridging to Pseudoperfect -/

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
  let headRev := head.reverse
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
  (List.range (B0 + 1)).all (fun x => decide (x ∈ M) || canSumList headRev x) &&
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
  have hnd_headRev : head.reverse.Nodup := List.nodup_reverse.mpr hnd_head
  have hnd_tail : tail.Nodup := (List.nodup_append.mp hnd_split).2.1
  have hdisj_ht : ∀ x ∈ tail, x ∉ head.toFinset := by
    intro x hxt hxh
    exact (List.nodup_append.mp hnd_split).2.2 x (List.mem_toFinset.mp hxh) x hxt rfl
  have hcov_head_all : ∀ x, x ≤ B0 → x ∉ M → IsSubsetSum head.toFinset x := by
    intro x hx hxM
    have h1 := hrange x (by omega)
    rcases h1 with hm | hc
    · exact absurd hm hxM
    · simpa [List.toFinset_reverse] using canSumList_sound hnd_headRev hc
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
  let dsRev := ds'.reverse
  strictlySorted ds' &&
  ds'.all (fun d => decide (d ∣ u)) &&
  (List.range q).all (fun r =>
    (List.range (R / q + 1)).any (fun j =>
      let s := r + j * q
      decide (s ≤ R) && canSumList dsRev s))

private lemma checkCRS_sound {u R q : ℕ} {ds : List ℕ} (hu0 : u ≠ 0) (hq0 : 0 < q)
    (hchk : checkCRS u R q ds = true) :
    ∀ r < q, ∃ s ≤ R, s % q = r ∧ IsSubsetSum u.divisors s := by
  dsimp only [checkCRS] at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
    decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hss, hdvd⟩, hres⟩
  set ds' := ds.filter (fun d => decide (d ≤ R))
  have hnd : ds'.Nodup := strictlySorted_nodup hss
  have hndRev : ds'.reverse.Nodup := List.nodup_reverse.mpr hnd
  have hsub : ds'.toFinset ⊆ u.divisors := by
    intro d hd
    exact Nat.mem_divisors.mpr ⟨hdvd d (List.mem_toFinset.mp hd), hu0⟩
  intro r hr
  obtain ⟨j, _, hsR, hcan⟩ := hres r hr
  have hmod : (r + j * q) % q = r := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  have hss_r : IsSubsetSum ds'.toFinset (r + j * q) := by
    simpa [List.toFinset_reverse] using canSumList_sound hndRev hcan
  exact ⟨r + j * q, hsR, hmod, isSubsetSum_mono hsub hss_r⟩

private lemma crs_mono_dvd {u v R q : ℕ} (huv : u ∣ v) (hv0 : v ≠ 0)
    (hcrs : ∀ r < q, ∃ s ≤ R, s % q = r ∧ IsSubsetSum u.divisors s) :
    ∀ r < q, ∃ s ≤ R, s % q = r ∧ IsSubsetSum v.divisors s := by
  have hsub : u.divisors ⊆ v.divisors := fun d hd =>
    Nat.mem_divisors.mpr ⟨dvd_trans (Nat.mem_divisors.mp hd).1 huv, hv0⟩
  intro r hr
  obtain ⟨s, hsR, hmod, hss⟩ := hcrs r hr
  exact ⟨s, hsR, hmod, isSubsetSum_mono hsub hss⟩

private lemma card_divisors_of_two {b p1 e1 p2 e2 : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (h12 : p1 < p2)
    (hb : b = p1 ^ e1 * p2 ^ e2) :
    b.divisors.card = (e1 + 1) * (e2 + 1) := by
  have hcop : (p1 ^ e1).Coprime (p2 ^ e2) :=
    ((hp1.coprime_iff_not_dvd).mpr (fun hd => by
      have := (Nat.prime_dvd_prime_iff_eq hp1 hp2).mp hd; omega)).pow _ _
  have hcard_pp : ∀ (p e : ℕ), p.Prime → (p ^ e).divisors.card = e + 1 := fun p e hp => by
    rw [Nat.divisors_prime_pow hp, card_map, card_range]
  rw [hb, hcop.card_divisors_mul, hcard_pp p1 e1 hp1, hcard_pp p2 e2 hp2]

private lemma card_divisors_of_three {b p1 e1 p2 e2 p3 e3 : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3)
    (hb : b = p1 ^ e1 * p2 ^ e2 * p3 ^ e3) :
    b.divisors.card = (e1 + 1) * (e2 + 1) * (e3 + 1) := by
  have hcop : ∀ a b : ℕ, a.Prime → b.Prime → a < b → a.Coprime b := fun a b ha hb hlt =>
    (ha.coprime_iff_not_dvd).mpr (fun hd => by have := (Nat.prime_dvd_prime_iff_eq ha hb).mp hd; omega)
  have hc12_3 : (p1 ^ e1 * p2 ^ e2).Coprime (p3 ^ e3) :=
    ((hcop _ _ hp1 hp3 (by omega)).pow _ _).mul_left ((hcop _ _ hp2 hp3 h23).pow _ _)
  have hcard_pp : ∀ (p e : ℕ), p.Prime → (p ^ e).divisors.card = e + 1 := fun p e hp => by
    rw [Nat.divisors_prime_pow hp, card_map, card_range]
  rw [hb, hc12_3.card_divisors_mul, card_divisors_of_two hp1 hp2 h12 rfl, hcard_pp p3 e3 hp3]

private lemma card_divisors_of_four {b p1 e1 p2 e2 p3 e3 p4 e4 : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (hb : b = p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) :
    b.divisors.card = (e1 + 1) * (e2 + 1) * (e3 + 1) * (e4 + 1) := by
  have hcop : ∀ a b : ℕ, a.Prime → b.Prime → a < b → a.Coprime b := fun a b ha hb hlt =>
    (ha.coprime_iff_not_dvd).mpr (fun hd => by have := (Nat.prime_dvd_prime_iff_eq ha hb).mp hd; omega)
  have hc123_4 : (p1 ^ e1 * p2 ^ e2 * p3 ^ e3).Coprime (p4 ^ e4) :=
    (((hcop _ _ hp1 hp4 (by omega)).pow _ _).mul_left ((hcop _ _ hp2 hp4 (by omega)).pow _ _)).mul_left
      ((hcop _ _ hp3 hp4 h34).pow _ _)
  have hcard_pp : ∀ (p e : ℕ), p.Prime → (p ^ e).divisors.card = e + 1 := fun p e hp => by
    rw [Nat.divisors_prime_pow hp, card_map, card_range]
  rw [hb, hc123_4.card_divisors_mul, card_divisors_of_three hp1 hp2 hp3 h12 h23 rfl,
    hcard_pp p4 e4 hp4]

private lemma sp_of_two {b p1 e1 p2 e2 : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (h12 : p1 < p2)
    (hb : b = p1 ^ e1 * p2 ^ e2) :
    ∑ d ∈ b.properDivisors, d = powerSum p1 e1 * powerSum p2 e2 - b := by
  have h1 := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := b)
  have h2 := sigma_eq_prod_two hp1 hp2 h12 hb
  omega

private lemma sp_of_three {b p1 e1 p2 e2 p3 e3 : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3)
    (hb : b = p1 ^ e1 * p2 ^ e2 * p3 ^ e3) :
    ∑ d ∈ b.properDivisors, d = powerSum p1 e1 * powerSum p2 e2 * powerSum p3 e3 - b := by
  have h1 := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := b)
  have h2 := sigma_eq_prod_three hp1 hp2 hp3 h12 h23 hb
  omega

private lemma sp_of_four {b p1 e1 p2 e2 p3 e3 p4 e4 : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (hb : b = p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) :
    ∑ d ∈ b.properDivisors, d =
      powerSum p1 e1 * powerSum p2 e2 * powerSum p3 e3 * powerSum p4 e4 - b := by
  have h1 := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := b)
  have h2 := sigma_eq_prod_four hp1 hp2 hp3 hp4 h12 h23 h34 hb
  omega

private lemma properDivisors_mul_prime_decomp_gen {q e u : ℕ} (hq : q.Prime)
    (hcop : q.Coprime u) (hu : 0 < u) :
    (q * (q ^ e * u)).properDivisors = u.divisors ∪ (q ^ e * u).properDivisors.image (q * ·) ∧
    Disjoint u.divisors ((q ^ e * u).properDivisors.image (q * ·)) := by
  have hm0 : 0 < q ^ e * u := Nat.mul_pos (pow_pos hq.pos e) hu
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
    have hj1 : 1 ≤ j := le_trans he0 hle
    have hmono : ∑ d ∈ (q ^ e0 * u).properDivisors, d ≤ ∑ d ∈ (q ^ j * u).properDivisors, d := by
      have heq : q ^ j * u = (q ^ e0 * u) * q ^ (j - e0) := by
        have h1 : q ^ j = q ^ e0 * q ^ (j - e0) := by rw [← pow_add, Nat.add_sub_of_le hle]
        rw [h1]; ring
      rw [heq]
      exact sum_properDivisors_mono_mul (Nat.mul_pos (pow_pos hq.pos e0) (by omega))
        (Nat.one_le_pow _ _ hq.pos)
    have hstep := properDivisors_covers_crs_step hq hq3 hj1 hcop hu hMlt
      (by omega) (by omega) hcrs ih
    have heq : q ^ (j + 1) * u = q * (q ^ j * u) := by rw [pow_succ']; ring
    rw [heq]
    exact hstep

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

/- Bridging to n.Pseudoperfect for H2: ratio <= 6, requires only 3 <= 2*m - sigma(m) and 19 <= p6 -/
set_option maxHeartbeats 800000 in
private lemma pseudoperfect_of_bridge_H2 {m p6 e6 A : ℕ} {M : List ℕ}
    (hm_bd : 102 * A + 100 ≤ m) (hA1 : 1 ≤ A) (hMlt : ∀ x ∈ M, x < A)
    (hp6 : p6.Prime) (hp6_19 : 19 ≤ p6) (hcop : m.Coprime p6) (he6 : 1 ≤ e6)
    (hd3 : 3 ≤ 2 * m - ∑ d ∈ m.divisors, d)
    (hab : (m * p6 ^ e6).Abundant)
    (hdef_m : m.Deficient)
    (hdef_prev : (m * p6 ^ (e6 - 1)).Deficient)
    (hcov_m : ∀ k, k ≤ (∑ d ∈ m.properDivisors, d) - A → k ∉ M → IsSubsetSum m.properDivisors k)
    (hdense : ∀ x, 1 ≤ x → x ≤ m → ∃ d, d ∣ m ∧ d ≤ x ∧ x ≤ 6 * d)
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
  -- Show 36 * m < 19 * sm (from p6 >= 19 and n abundant)
  have hratio : 36 * m < 19 * sm := by
    have hps := powerSum_step_le_ceil (p := p6) (b := 19) (e := e6) (by decide) hp6_19
    have h1 : 2 * (m * p6 ^ e6) * 18 < sm * powerSum p6 e6 * 18 := by
      rw [← hsn_eq]
      exact Nat.mul_lt_mul_of_pos_right hsn_gt (by decide)
    have h2 : sm * (powerSum p6 e6 * 18) ≤ sm * (19 * p6 ^ e6) :=
      Nat.mul_le_mul_left sm hps
    have h3 : (36 * m) * p6 ^ e6 < (19 * sm) * p6 ^ e6 := by linarith
    exact Nat.lt_of_mul_lt_mul_right h3
  set delta := sn - 2 * n
  have hm_sub : m.properDivisors ⊆ n.properDivisors := by
    intro d hd
    obtain ⟨hdm, hdlt⟩ := Nat.mem_properDivisors.mp hd
    have hmn : m < n := lt_mul_of_one_lt_right hm0 (one_lt_pow₀ hp6.one_lt (by omega))
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left hdm _, hdlt.trans hmn⟩
  -- Key bound: (2*m - sm) * p6 < 2 * m, so 3 * p6 < 2 * m, giving p6 <= R = S - 2*A + 1!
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
  set R := S - 2 * A + 1
  have hp6R : p6 ≤ R := by
    have h3p : 3 * p6 < 2 * m := lt_of_le_of_lt (Nat.mul_le_mul_right p6 hd3) hd_p6_lt
    dsimp only [R]
    omega
  set L := 2 * m - sm + 2 * A
  have h7LR : 7 * L ≤ R := by dsimp only [L, R]; omega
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

/- ### Section 3: Verified base cases and CRS certificates -/

private lemma base_315 : checkBaseDivList 315 12 4 3 [2] (divList3 3 2 5 1 7 1) = true := by decide +kernel
private lemma base_315_307 : checkBaseDivList 96705 24 12 3 [2] (divList4 3 2 5 1 7 1 307 1) = true := by decide +kernel
private lemma crs_315_307 : checkCRS 315 309 307 (divList3 3 2 5 1 7 1) = true := by decide +kernel
private lemma crs_315_311 : checkCRS 315 624 311 (divList3 3 2 5 1 7 1) = true := by decide +kernel

private lemma base_675 : checkBaseDivList 675 12 8 23 [2, 7, 11, 22] (divList3 3 3 5 2 1 0) = true := by decide +kernel
private lemma crs_25_3 : checkCRS 25 5 3 (divList3 5 2 1 0 1 0) = true := by decide +kernel
private lemma crs_27_5 : checkCRS 27 12 5 (divList3 3 3 1 0 1 0) = true := by decide +kernel

private lemma base_27_5_11 : checkBaseDivList 1485 16 8 23 [2, 7, 22] (divList3 3 3 5 1 11 1) = true := by decide +kernel
private lemma base_27_5_13 : checkBaseDivList 1755 16 7 12 [2, 7, 11] (divList3 3 3 5 1 13 1) = true := by decide +kernel
private lemma base_27_5_17 : checkBaseDivList 2295 16 6 12 [2, 7, 11] (divList3 3 3 5 1 17 1) = true := by decide +kernel
private lemma base_27_5_19 : checkBaseDivList 2565 16 8 27 [2, 7, 11, 26] (divList3 3 3 5 1 19 1) = true := by decide +kernel
private lemma base_27_5_23 : checkBaseDivList 3105 16 9 35 [2, 7, 11, 22, 34] (divList3 3 3 5 1 23 1) = true := by decide +kernel
private lemma base_27_5_29 : checkBaseDivList 3915 16 10 68 [2, 7, 11, 22, 26, 67] (divList3 3 3 5 1 29 1) = true := by decide +kernel
private lemma base_27_5_31 : checkBaseDivList 4185 16 9 39 [2, 7, 11, 22, 26, 38] (divList3 3 3 5 1 31 1) = true := by decide +kernel
private lemma crs_5_3 : checkCRS 5 5 3 (divList3 5 1 1 0 1 0) = true := by decide +kernel
private lemma crs_135_11 : checkCRS 135 18 11 (divList3 3 3 5 1 1 0) = true := by decide +kernel
private lemma crs_135_13 : checkCRS 135 24 13 (divList3 3 3 5 1 1 0) = true := by decide +kernel
private lemma crs_135_17 : checkCRS 135 28 17 (divList3 3 3 5 1 1 0) = true := by decide +kernel
private lemma crs_135_19 : checkCRS 135 45 19 (divList3 3 3 5 1 1 0) = true := by decide +kernel
private lemma crs_135_23 : checkCRS 135 57 23 (divList3 3 3 5 1 1 0) = true := by decide +kernel
private lemma crs_135_29 : checkCRS 135 55 29 (divList3 3 3 5 1 1 0) = true := by decide +kernel
private lemma crs_135_31 : checkCRS 135 69 31 (divList3 3 3 5 1 1 0) = true := by decide +kernel

private lemma base_9_5_11 : checkBaseDivList 495 12 8 23 [2, 7, 22] (divList3 3 2 5 1 11 1) = true := by decide +kernel
private lemma base_9_5_13 : checkBaseDivList 585 12 9 36 [2, 7, 11, 35] (divList3 3 2 5 1 13 1) = true := by decide +kernel
private lemma base_9_5_169 : checkBaseDivList 7605 18 9 36 [2, 7, 11, 35] (divList3 3 2 5 1 13 2) = true := by decide +kernel
private lemma base_9_5_19 : checkBaseDivList 855 12 10 57 [2, 7, 11, 26, 41, 56] (divList3 3 2 5 1 19 1) = true := by decide +kernel
private lemma base_9_5_361 : checkBaseDivList 16245 18 10 57 [2, 7, 11, 26, 41, 56] (divList3 3 2 5 1 19 2) = true := by decide +kernel
private lemma crs_45_11 : checkCRS 45 18 11 (divList3 3 2 5 1 1 0) = true := by decide +kernel
private lemma crs_45_13 : checkCRS 45 24 13 (divList3 3 2 5 1 1 0) = true := by decide +kernel
private lemma crs_45_17 : checkCRS 45 28 17 (divList3 3 2 5 1 1 0) = true := by decide +kernel
private lemma crs_45_19 : checkCRS 45 45 19 (divList3 3 2 5 1 1 0) = true := by decide +kernel

private lemma base_9_5_17_19 : checkBaseDivList 14535 24 6 12 [2, 7, 11] (divList4 3 2 5 1 17 1 19 1) = true := by decide +kernel
private lemma base_9_5_17_23 : checkBaseDivList 17595 24 6 12 [2, 7, 11] (divList4 3 2 5 1 17 1 23 1) = true := by decide +kernel
private lemma base_9_5_17_29 : checkBaseDivList 22185 24 7 12 [2, 7, 11] (divList4 3 2 5 1 17 1 29 1) = true := by decide +kernel
private lemma base_9_5_17_31 : checkBaseDivList 23715 24 7 12 [2, 7, 11] (divList4 3 2 5 1 17 1 31 1) = true := by decide +kernel
private lemma crs_765_19 : checkCRS 765 30 19 (divList3 3 2 5 1 17 1) = true := by decide +kernel
private lemma crs_765_23 : checkCRS 765 34 23 (divList3 3 2 5 1 17 1) = true := by decide +kernel
private lemma crs_765_29 : checkCRS 765 40 29 (divList3 3 2 5 1 17 1) = true := by decide +kernel
private lemma crs_765_31 : checkCRS 765 42 31 (divList3 3 2 5 1 17 1) = true := by decide +kernel

private lemma base_9_25_11 : checkBaseDivList 2475 18 8 23 [2, 7, 22] (divList3 3 2 5 2 11 1) = true := by decide +kernel
private lemma base_9_25_13 : checkBaseDivList 2925 18 7 12 [2, 7, 11] (divList3 3 2 5 2 13 1) = true := by decide +kernel
private lemma base_9_25_17 : checkBaseDivList 3825 18 6 12 [2, 7, 11] (divList3 3 2 5 2 17 1) = true := by decide +kernel
private lemma base_9_25_19 : checkBaseDivList 4275 18 7 12 [2, 7, 11] (divList3 3 2 5 2 19 1) = true := by decide +kernel
private lemma base_9_25_23 : checkBaseDivList 5175 18 8 23 [2, 7, 11, 22] (divList3 3 2 5 2 23 1) = true := by decide +kernel
private lemma base_9_25_29 : checkBaseDivList 6525 18 9 37 [2, 7, 11, 22, 36] (divList3 3 2 5 2 29 1) = true := by decide +kernel
private lemma base_9_25_31 : checkBaseDivList 6975 18 10 68 [2, 7, 11, 22, 67] (divList3 3 2 5 2 31 1) = true := by decide +kernel
private lemma base_9_25_29_31 : checkBaseDivList 202275 36 8 23 [2, 7, 11, 22] (divList4 3 2 5 2 29 1 31 1) = true := by decide +kernel
private lemma crs_9_5 : checkCRS 9 12 5 (divList3 3 2 1 0 1 0) = true := by decide +kernel
private lemma crs_225_11 : checkCRS 225 18 11 (divList3 3 2 5 2 1 0) = true := by decide +kernel
private lemma crs_225_13 : checkCRS 225 24 13 (divList3 3 2 5 2 1 0) = true := by decide +kernel
private lemma crs_225_17 : checkCRS 225 28 17 (divList3 3 2 5 2 1 0) = true := by decide +kernel
private lemma crs_225_19 : checkCRS 225 30 19 (divList3 3 2 5 2 1 0) = true := by decide +kernel
private lemma crs_225_23 : checkCRS 225 45 23 (divList3 3 2 5 2 1 0) = true := by decide +kernel
private lemma crs_225_29 : checkCRS 225 65 29 (divList3 3 2 5 2 1 0) = true := by decide +kernel
private lemma crs_225_31 : checkCRS 225 53 31 (divList3 3 2 5 2 1 0) = true := by decide +kernel

/- Special fast certificate for 315 * 311 = 97965 (avoids B0 = 4353 backtracking) -/
private def checkTight315_311 : Bool :=
  let ds := divList4 3 2 5 1 7 1 311 1
  tightlySorted ds &&
  decide (ds.head? = some 1) &&
  decide (ds.getLast? = some 97965) &&
  ds.all (fun d => decide (d ∣ 97965))

private lemma tight_315_311_chk : checkTight315_311 = true := by decide +kernel

private def check315_311_low : Bool :=
  let ds315 := divList3 3 2 5 1 7 1
  let dsRev := ds315.reverse
  let M := [2, 307, 310, 313, 622, 625, 628, 1240, 1243, 1246]
  strictlySorted ds315 &&
  ds315.all (fun d => decide (d ∣ 315)) &&
  (List.range 1557).all (fun k =>
    decide (k ∈ M) ||
    [0, 1, 3, 4, 5].any (fun q =>
      decide (311 * q ≤ k) && decide (k - 311 * q ≤ 624) &&
      canSumList dsRev (k - 311 * q)))

private lemma low_315_311_chk : check315_311_low = true := by decide +kernel

private lemma base_315_311_cov :
    (∀ x, 1 ≤ x → x ≤ 97965 → ∃ d, d ∣ 97965 ∧ d ≤ x ∧ x ≤ 3 * d) ∧
    (∀ x, x ≤ (∑ d ∈ (97965 : ℕ).properDivisors, d) - 1247 →
      x ∉ [2, 307, 310, 313, 622, 625, 628, 1240, 1243, 1246] →
      IsSubsetSum (97965 : ℕ).properDivisors x) := by
  have hdense : ∀ x, 1 ≤ x → x ≤ 97965 → ∃ d, d ∣ 97965 ∧ d ≤ x ∧ x ≤ 3 * d := by
    have h := tight_315_311_chk
    dsimp only [checkTight315_311] at h
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact ratioThree_cover h.1.1.1 h.2 h.1.1.2 h.1.2
  refine ⟨hdense, ?_⟩
  have hcard315 : (315 : ℕ).divisors.card = 12 :=
    card_divisors_of_three (b := 315) (p1 := 3) (e1 := 2) (p2 := 5) (e2 := 1) (p3 := 7) (e3 := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_, _, _, hcov315⟩ := checkBaseDivList_sound (by decide) hcard315 base_315
  have hsp315 : ∑ d ∈ (315 : ℕ).properDivisors, d = 309 := by
    rw [sp_of_three (b := 315) (p1 := 3) (e1 := 2) (p2 := 5) (e2 := 1) (p3 := 7) (e3 := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    decide
  have hsp97965 : ∑ d ∈ (97965 : ℕ).properDivisors, d = 96723 := by
    rw [sp_of_four (b := 97965) (p1 := 3) (e1 := 2) (p2 := 5) (e2 := 1) (p3 := 7) (e3 := 1)
      (p4 := 311) (e4 := 1) (by decide) (by decide) (by decide) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num)]
    norm_num [powerSum]
  have hcrs := checkCRS_sound (by decide : (315 : ℕ) ≠ 0) (by decide : 0 < 311) crs_315_311
  have hdecomp_raw := properDivisors_mul_prime_decomp_gen (q := 311) (e := 0) (u := 315)
    (by norm_num) (by norm_num) (by decide)
  have heq97965 : 311 * (311 ^ 0 * 315) = 97965 := by decide
  have heq315 : 311 ^ 0 * 315 = 315 := by decide
  rw [heq97965, heq315] at hdecomp_raw
  obtain ⟨hdecomp, hdisj⟩ := hdecomp_raw
  have hlow := low_315_311_chk
  dsimp only [check315_311_low] at hlow
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
    Bool.or_eq_true, decide_eq_true_eq] at hlow
  rcases hlow with ⟨⟨hss315, hdvd315⟩, hrange_low⟩
  have hnd315 : (divList3 3 2 5 1 7 1).reverse.Nodup :=
    List.nodup_reverse.mpr (strictlySorted_nodup hss315)
  have hsub315 : (divList3 3 2 5 1 7 1).toFinset ⊆ (315 : ℕ).divisors := fun d hd =>
    Nat.mem_divisors.mpr ⟨hdvd315 d (List.mem_toFinset.mp hd), by decide⟩
  have hq_ss : ∀ q ∈ ([0, 1, 3, 4, 5] : List ℕ), IsSubsetSum (315 : ℕ).properDivisors q := by
    intro q hq
    exact hcov315 q (by rw [hsp315]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢; omega)
  have combine : ∀ s t, IsSubsetSum (315 : ℕ).divisors s → IsSubsetSum (315 : ℕ).properDivisors t →
      IsSubsetSum (97965 : ℕ).properDivisors (s + 311 * t) := by
    intro s t ⟨T1, hT1, hsum1⟩ ⟨T2, hT2, hsum2⟩
    refine ⟨T1 ∪ T2.image (311 * ·), ?_, ?_⟩
    · rw [hdecomp]; exact union_subset_union hT1 (image_subset_image hT2)
    · have hd12 : Disjoint T1 (T2.image (311 * ·)) :=
        Disjoint.mono hT1 (image_subset_image hT2) hdisj
      rw [sum_union hd12, sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left (by decide) h),
        ← mul_sum, hsum1, hsum2]
  have hhalf : ∀ k, k ≤ 48361 →
      k ∉ [2, 307, 310, 313, 622, 625, 628, 1240, 1243, 1246] →
      IsSubsetSum (97965 : ℕ).properDivisors k := by
    intro k hk hkM
    by_cases hlt : k < 1557
    · rcases hrange_low k hlt with hmem | ⟨q, hqmem, ⟨hqle, _⟩, hcan⟩
      · exact absurd hmem hkM
      · have hs : IsSubsetSum (315 : ℕ).divisors (k - 311 * q) :=
          isSubsetSum_mono hsub315 (by simpa [List.toFinset_reverse] using canSumList_sound hnd315 hcan)
        have hcomb := combine (k - 311 * q) q hs (hq_ss q hqmem)
        have heq : k - 311 * q + 311 * q = k := Nat.sub_add_cancel hqle
        simpa [heq] using hcomb
    · obtain ⟨s, hsR, hmod, hss_s⟩ := hcrs (k % 311) (Nat.mod_lt k (by decide))
      have hsq : 311 ∣ k - s := by
        have hdm1 := Nat.div_add_mod k 311
        have hdm2 := Nat.div_add_mod s 311
        refine ⟨k / 311 - s / 311, ?_⟩
        rw [Nat.mul_sub_left_distrib]; omega
      obtain ⟨t, ht_eq⟩ := hsq
      have ht_lo : 3 ≤ t := by omega
      have ht_hi : t ≤ 306 := by omega
      have ht_ss : IsSubsetSum (315 : ℕ).properDivisors t :=
        hcov315 t (by rw [hsp315]; omega) (by simp; omega)
      have hcomb := combine s t hss_s ht_ss
      have heq : s + 311 * t = k := by omega
      simpa [heq] using hcomb
  intro x hx hxM
  rw [hsp97965] at hx
  by_cases hle : x ≤ 48361
  · exact hhalf x hle hxM
  · have hx'le : 96723 - x ≤ 48361 := by omega
    have hx'ge : 1247 ≤ 96723 - x := by omega
    have hx'M : 96723 - x ∉ [2, 307, 310, 313, 622, 625, 628, 1240, 1243, 1246] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    have hcompl := isSubsetSum_compl (hhalf (96723 - x) hx'le hx'M)
    rw [hsp97965] at hcompl
    have heq : 96723 - (96723 - x) = x := by omega
    simpa [heq] using hcompl

/- ### Section 4: Fast computable checkers (d4 >= 5, p3=29 delta!=36, and 3,5 not | sigma(m)) -/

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

private lemma primes11To2200_complete_chk : checkPrimeListComplete 1096 11 primes11To2200 = true := by decide +kernel
private lemma primes11To2200_sorted_chk : strictlySorted primes11To2200 = true := by decide +kernel

private def primesMod30 : List ℕ :=
  [13, 31, 37, 43, 61, 67, 73, 97, 103, 127, 151, 157, 163, 181, 193, 211, 223, 241, 271, 277, 283,
   307, 313, 331, 337, 367, 373, 397, 421, 433, 457, 463, 487, 523, 541, 547, 571, 577, 601, 607,
   613, 631, 643, 661, 673, 691, 727, 733, 751, 757, 787, 811, 823, 853, 877, 883, 907, 937, 967,
   991, 997, 1021, 1033, 1051, 1063, 1087, 1093, 1117, 1123, 1153, 1171, 1201, 1213, 1231, 1237,
   1291, 1297, 1303, 1321, 1327, 1381, 1423, 1447, 1453, 1471, 1483, 1531, 1543, 1567, 1597, 1621,
   1627, 1657, 1663, 1693, 1723, 1741, 1747, 1753, 1777, 1783, 1801, 1831, 1861, 1867, 1873, 1933,
   1951, 1987, 1993, 2011, 2017, 2053, 2083, 2113, 2131, 2137, 2143, 2161]

private lemma primesMod30_eq_filter :
    primesMod30 = primes11To2200.filter (fun p => decide (p % 30 = 1 ∨ p % 30 = 7 ∨ p % 30 = 13)) := by
  decide +kernel

private lemma primesMod30_sorted_chk : strictlySorted primesMod30 = true := by decide +kernel

private lemma mem_primes11To2200 {p : ℕ} (hp : p.Prime) (h1 : 11 ≤ p) (h2 : p ≤ 2201) :
    p ∈ primes11To2200 :=
  checkPrimeListComplete_sound (by decide) (by decide) primes11To2200_complete_chk p hp h1 (by omega)

private lemma mem_primesMod30 {p : ℕ} (hp : p.Prime) (h1 : 11 ≤ p) (h2 : p ≤ 2201)
    (h3 : (1 + p) % 3 ≠ 0) (h5 : (1 + p) % 5 ≠ 0) : p ∈ primesMod30 := by
  rw [primesMod30_eq_filter, List.mem_filter]
  refine ⟨mem_primes11To2200 hp h1 h2, ?_⟩
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hne3 : p % 3 ≠ 0 := fun h0 => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp (Nat.dvd_of_mod_eq_zero h0); omega
  have hne5 : p % 5 ≠ 0 := fun h0 => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp (Nat.dvd_of_mod_eq_zero h0); omega
  simp only [decide_eq_true_eq]
  have h30 : p % 30 < 30 := Nat.mod_lt p (by decide)
  have hr2 : (p % 30) % 2 = 1 := by omega
  have hr3 : (p % 30) % 3 ≠ 0 := by omega
  have hr5 : (p % 30) % 5 ≠ 0 := by omega
  have hr3p : (1 + p % 30) % 3 ≠ 0 := by omega
  have hr5p : (1 + p % 30) % 5 ≠ 0 := by omega
  generalize p % 30 = r at h30 hr2 hr3 hr5 hr3p hr5p ⊢
  interval_cases r <;> simp_all

/- Checker 1: No c4 = 3^e1 * 5^e2 * p3^e3 * p4^e4 < 2*10^7 (e1>=2, e2>=2, p3 in [11..53]) has 1 <= 2*c4 - s4 <= 4 -/
private def checkD4SqE4 (c3 s3 p4 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pw4, sp4 =>
    let c4 := c3 * pw4
    if 2 * 10 ^ 7 ≤ c4 then true
    else
      let s4 := s3 * sp4
      (decide (2 * c4 ≤ s4) || decide (5 ≤ 2 * c4 - s4)) &&
        checkD4SqE4 c3 s3 p4 fuel (pw4 * p4) (1 + p4 * sp4)

private def checkD4SqP4 (c3 s3 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, p4 =>
    if 2 * 10 ^ 7 ≤ c3 * p4 * p4 then true
    else
      checkD4SqE4 c3 s3 p4 15 (p4 * p4) (1 + p4 + p4 * p4) &&
        checkD4SqP4 c3 s3 fuel (p4 + 2)

private def checkD4C3 (c3 s3 p3 : ℕ) : Bool :=
  if 2 * c3 ≤ s3 then true
  else
    let d3 := 2 * c3 - s3
    let ok1 := [1, 2, 3, 4].all (fun d4 =>
      if (s3 + d4) % d3 = 0 then
        let q := (s3 + d4) / d3
        decide (q ≤ p3) || decide (2 * 10 ^ 7 ≤ c3 * q)
      else true)
    ok1 && checkD4SqP4 c3 s3 200 (p3 + 2)

private def checkD4E3 (c2 s2 p3 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pw3, sp3 =>
    let c3 := c2 * pw3
    if 2 * 10 ^ 7 ≤ c3 * (p3 + 2) then true
    else
      let s3 := s2 * sp3
      checkD4C3 c3 s3 p3 && checkD4E3 c2 s2 p3 fuel (pw3 * p3) (1 + p3 * sp3)

private def checkD4E2 (c1 s1 p3 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pw2, sp2 =>
    let c2 := c1 * pw2
    if 2 * 10 ^ 7 ≤ c2 * p3 * (p3 + 2) then true
    else
      let s2 := s1 * sp2
      checkD4E3 c2 s2 p3 15 p3 (1 + p3) && checkD4E2 c1 s1 p3 fuel (pw2 * 5) (1 + 5 * sp2)

private def checkD4E1 (p3 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pw1, sp1 =>
    if 2 * 10 ^ 7 ≤ pw1 * 25 * p3 * (p3 + 2) then true
    else
      checkD4E2 pw1 sp1 p3 15 25 31 && checkD4E1 p3 fuel (pw1 * 3) (1 + 3 * sp1)

private def checkD4All : Bool :=
  [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53].all (fun p3 => checkD4E1 p3 20 9 13)

private lemma d4_all_chk : checkD4All = true := by decide +kernel

private lemma checkD4SqE4_sound {c3 s3 p4 fuel e4 : ℕ}
    (hp4_pos : 1 ≤ p4) (he4 : 2 ≤ e4)
    (hchk : checkD4SqE4 c3 s3 p4 fuel (p4 ^ 2) (powerSum p4 2) = true)
    (hlt : c3 * p4 ^ e4 < 2 * 10 ^ 7)
    (hdef : s3 * powerSum p4 e4 < 2 * (c3 * p4 ^ e4)) :
    5 ≤ 2 * (c3 * p4 ^ e4) - s3 * powerSum p4 e4 := by
  have haux : ∀ fuel k, 2 ≤ k → k ≤ e4 →
      checkD4SqE4 c3 s3 p4 fuel (p4 ^ k) (powerSum p4 k) = true →
      5 ≤ 2 * (c3 * p4 ^ e4) - s3 * powerSum p4 e4 := by
    intro fuel
    induction fuel with
    | zero => intro k _ _ h; simp [checkD4SqE4] at h
    | succ f ih =>
      intro k hk2 hke h
      simp only [checkD4SqE4] at h
      by_cases hbig : 2 * 10 ^ 7 ≤ c3 * p4 ^ k
      · exfalso
        have : c3 * p4 ^ k ≤ c3 * p4 ^ e4 := Nat.mul_le_mul_left c3 (Nat.pow_le_pow_right hp4_pos hke)
        omega
      · simp only [hbig, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
        by_cases hkeq : k = e4
        · subst hkeq
          rcases h.1 with hge | h5
          · omega
          · exact h5
        · have hnext : checkD4SqE4 c3 s3 p4 f (p4 ^ (k + 1)) (powerSum p4 (k + 1)) = true := by
            rw [← (pow_succ p4 k).symm, ← (powerSum_succ_eq p4 k).symm]; exact h.2
          exact ih (k + 1) (by omega) (by omega) hnext
  exact haux fuel 2 le_rfl he4 hchk

private lemma checkD4SqP4_sound {c3 s3 p4 fuel cur e4 : ℕ}
    (hp4 : p4.Prime) (he4 : 2 ≤ e4) (hodd_cur : cur % 2 = 1) (hodd_p4 : p4 % 2 = 1)
    (hcur_le : cur ≤ p4)
    (hchk : checkD4SqP4 c3 s3 fuel cur = true)
    (hlt : c3 * p4 ^ e4 < 2 * 10 ^ 7)
    (hdef : s3 * powerSum p4 e4 < 2 * (c3 * p4 ^ e4)) :
    5 ≤ 2 * (c3 * p4 ^ e4) - s3 * powerSum p4 e4 := by
  induction fuel generalizing cur with
  | zero => simp [checkD4SqP4] at hchk
  | succ f ih =>
    simp only [checkD4SqP4] at hchk
    by_cases hbig : 2 * 10 ^ 7 ≤ c3 * cur * cur
    · exfalso
      have h1 : cur * cur ≤ p4 ^ e4 := by
        calc cur * cur ≤ p4 * p4 := Nat.mul_le_mul hcur_le hcur_le
          _ = p4 ^ 2 := (sq p4).symm
          _ ≤ p4 ^ e4 := Nat.pow_le_pow_right hp4.pos he4
      have : c3 * cur * cur ≤ c3 * p4 ^ e4 := by
        rw [mul_assoc]; exact Nat.mul_le_mul_left c3 h1
      omega
    · simp only [hbig, ↓reduceIte, Bool.and_eq_true] at hchk
      by_cases heq : cur = p4
      · subst heq
        have hchk' : checkD4SqE4 c3 s3 cur 15 (cur ^ 2) (powerSum cur 2) = true := by
          have h1 : cur ^ 2 = cur * cur := sq cur
          have h2 : powerSum cur 2 = 1 + cur + cur * cur := by simp [powerSum, sq]
          rw [h1, h2]; exact hchk.1
        exact checkD4SqE4_sound hp4.pos he4 hchk' hlt hdef
      · exact ih (by omega) (by omega) hchk.2

private lemma checkD4C3_sound {c3 s3 p3 p4 e4 : ℕ}
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp3_3 : 3 ≤ p3) (h34 : p3 < p4) (he4 : 1 ≤ e4)
    (hchk : checkD4C3 c3 s3 p3 = true)
    (hc3_def : s3 < 2 * c3)
    (hlt : c3 * p4 ^ e4 < 2 * 10 ^ 7)
    (hdef : s3 * powerSum p4 e4 < 2 * (c3 * p4 ^ e4)) :
    5 ≤ 2 * (c3 * p4 ^ e4) - s3 * powerSum p4 e4 := by
  simp only [checkD4C3] at hchk
  have hnot : ¬ 2 * c3 ≤ s3 := by omega
  simp only [hnot, ↓reduceIte, Bool.and_eq_true, List.all_eq_true] at hchk
  by_cases he4_1 : e4 = 1
  · subst he4_1
    have hps1 : powerSum p4 1 = 1 + p4 := by simp [powerSum]
    rw [pow_one] at hdef hlt ⊢
    rw [hps1] at hdef ⊢
    by_contra! hlt5
    set d4 := 2 * (c3 * p4) - s3 * (1 + p4)
    have hd4_mem : d4 ∈ ([1, 2, 3, 4] : List ℕ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    have h1 := hchk.1 d4 hd4_mem
    have heq_mul : (2 * c3 - s3) * p4 = s3 + d4 := by
      have hexp : s3 * (1 + p4) = s3 + s3 * p4 := by ring
      have hexp2 : (2 * c3 - s3) * p4 = 2 * (c3 * p4) - s3 * p4 := by
        rw [Nat.mul_sub_right_distrib]; ring_nf
      omega
    have hmod0 : (s3 + d4) % (2 * c3 - s3) = 0 := by
      rw [← heq_mul, Nat.mul_mod_right]
    have hdiv_eq : (s3 + d4) / (2 * c3 - s3) = p4 := by
      rw [← heq_mul, Nat.mul_div_cancel_left p4 (by omega)]
    simp only [hmod0, ↓reduceIte, hdiv_eq, Bool.or_eq_true, decide_eq_true_eq] at h1
    omega
  · have hp3_odd : p3 % 2 = 1 := hp3.eq_two_or_odd.resolve_left (by omega)
    have hp4_odd : p4 % 2 = 1 := hp4.eq_two_or_odd.resolve_left (by omega)
    have hp4_step : p3 + 2 ≤ p4 := odd_prime_step hp3 hp4 hp3_3 h34
    exact checkD4SqP4_sound hp4 (by omega) (by omega) hp4_odd hp4_step hchk.2 hlt hdef

private lemma d4_ge_five_of_small {p3 p4 e1 e2 e3 e4 : ℕ}
    (hp3 : p3.Prime) (hp4 : p4.Prime) (h34 : p3 < p4)
    (he1 : 2 ≤ e1) (he2 : 2 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hp3_in : p3 ∈ [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53])
    (hc3_def : (3 ^ e1 * 5 ^ e2 * p3 ^ e3).Deficient)
    (hc4_def : (3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4).Deficient)
    (hlt : 3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 < 2 * 10 ^ 7) :
    5 ≤ 2 * (3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4) -
      ∑ d ∈ (3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4).divisors, d := by
  have hp3_11 : 11 ≤ p3 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp3_in
    rcases hp3_in with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hp4_step : p3 + 2 ≤ p4 := odd_prime_step hp3 hp4 (by omega) h34
  have hs3_eq : ∑ d ∈ (3 ^ e1 * 5 ^ e2 * p3 ^ e3).divisors, d =
      powerSum 3 e1 * powerSum 5 e2 * powerSum p3 e3 :=
    sigma_eq_prod_three (by decide) (by decide) hp3 (by decide) (by omega) rfl
  have hs4_eq : ∑ d ∈ (3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4).divisors, d =
      powerSum 3 e1 * powerSum 5 e2 * powerSum p3 e3 * powerSum p4 e4 :=
    sigma_eq_prod_four (by decide) (by decide) hp3 hp4 (by decide) (by omega) h34 rfl
  have hs3_lt : powerSum 3 e1 * powerSum 5 e2 * powerSum p3 e3 < 2 * (3 ^ e1 * 5 ^ e2 * p3 ^ e3) := by
    rw [← hs3_eq]; exact deficient_sum_divisors hc3_def
  have hs4_lt : powerSum 3 e1 * powerSum 5 e2 * powerSum p3 e3 * powerSum p4 e4 <
      2 * (3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4) := by
    rw [← hs4_eq]; exact deficient_sum_divisors hc4_def
  rw [hs4_eq]
  have hall := d4_all_chk
  simp only [checkD4All, List.all_eq_true] at hall
  have h1 := hall p3 hp3_in
  have haux3 : ∀ c2 s2 fuel k, k ≤ e3 →
      checkD4E3 c2 s2 p3 fuel (p3 ^ k) (powerSum p3 k) = true →
      c2 * p3 ^ e3 * p4 ^ e4 < 2 * 10 ^ 7 →
      s2 * powerSum p3 e3 < 2 * (c2 * p3 ^ e3) →
      s2 * powerSum p3 e3 * powerSum p4 e4 < 2 * (c2 * p3 ^ e3 * p4 ^ e4) →
      5 ≤ 2 * (c2 * p3 ^ e3 * p4 ^ e4) - s2 * powerSum p3 e3 * powerSum p4 e4 := by
    intro c2 s2 fuel
    induction fuel with
    | zero => intro k _ h; simp [checkD4E3] at h
    | succ f ih =>
      intro k hke h hlt' hs3' hs4'
      simp only [checkD4E3] at h
      by_cases hbig : 2 * 10 ^ 7 ≤ c2 * p3 ^ k * (p3 + 2)
      · exfalso
        have hp3k : p3 ^ k ≤ p3 ^ e3 := Nat.pow_le_pow_right hp3.pos hke
        have hp4e : p3 + 2 ≤ p4 ^ e4 := le_trans hp4_step (le_self_pow₀ hp4.pos (by omega))
        have : c2 * p3 ^ k * (p3 + 2) ≤ c2 * p3 ^ e3 * p4 ^ e4 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left c2 hp3k) hp4e
        omega
      · simp only [hbig, ↓reduceIte, Bool.and_eq_true] at h
        by_cases hkeq : k = e3
        · subst hkeq
          exact checkD4C3_sound hp3 hp4 (by omega) h34 he4 h.1 hs3' hlt' hs4'
        · have hnext : checkD4E3 c2 s2 p3 f (p3 ^ (k + 1)) (powerSum p3 (k + 1)) = true := by
            rw [← (pow_succ p3 k).symm, ← (powerSum_succ_eq p3 k).symm]; exact h.2
          exact ih (k + 1) (by omega) hnext hlt' hs3' hs4'
  have haux2 : ∀ c1 s1 fuel k, 2 ≤ k → k ≤ e2 →
      checkD4E2 c1 s1 p3 fuel (5 ^ k) (powerSum 5 k) = true →
      c1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 < 2 * 10 ^ 7 →
      s1 * powerSum 5 e2 * powerSum p3 e3 < 2 * (c1 * 5 ^ e2 * p3 ^ e3) →
      s1 * powerSum 5 e2 * powerSum p3 e3 * powerSum p4 e4 < 2 * (c1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4) →
      5 ≤ 2 * (c1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4) - s1 * powerSum 5 e2 * powerSum p3 e3 * powerSum p4 e4 := by
    intro c1 s1 fuel
    induction fuel with
    | zero => intro k _ _ h; simp [checkD4E2] at h
    | succ f ih =>
      intro k hk2 hke h hlt' hs3' hs4'
      simp only [checkD4E2] at h
      by_cases hbig : 2 * 10 ^ 7 ≤ c1 * 5 ^ k * p3 * (p3 + 2)
      · exfalso
        have hp2k : 5 ^ k ≤ 5 ^ e2 := Nat.pow_le_pow_right (by decide) hke
        have hp3e : p3 ≤ p3 ^ e3 := le_self_pow₀ hp3.pos (by omega)
        have hp4e : p3 + 2 ≤ p4 ^ e4 := le_trans hp4_step (le_self_pow₀ hp4.pos (by omega))
        have : c1 * 5 ^ k * p3 * (p3 + 2) ≤ c1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left c1 hp2k) hp3e) hp4e
        omega
      · simp only [hbig, ↓reduceIte, Bool.and_eq_true] at h
        by_cases hkeq : k = e2
        · subst hkeq
          have h3' : checkD4E3 (c1 * 5 ^ k) (s1 * powerSum 5 k) p3 15 (p3 ^ 1) (powerSum p3 1) = true := by
            rw [pow_one, show powerSum p3 1 = 1 + p3 by simp [powerSum]]; exact h.1
          exact haux3 _ _ 15 1 he3 h3' hlt' hs3' hs4'
        · have hnext : checkD4E2 c1 s1 p3 f (5 ^ (k + 1)) (powerSum 5 (k + 1)) = true := by
            rw [← (pow_succ 5 k).symm, ← (powerSum_succ_eq 5 k).symm]; exact h.2
          exact ih (k + 1) (by omega) (by omega) hnext hlt' hs3' hs4'
  have haux1 : ∀ fuel k, 2 ≤ k → k ≤ e1 →
      checkD4E1 p3 fuel (3 ^ k) (powerSum 3 k) = true →
      5 ≤ 2 * (3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4) -
        powerSum 3 e1 * powerSum 5 e2 * powerSum p3 e3 * powerSum p4 e4 := by
    intro fuel
    induction fuel with
    | zero => intro k _ _ h; simp [checkD4E1] at h
    | succ f ih =>
      intro k hk2 hke h
      simp only [checkD4E1] at h
      by_cases hbig : 2 * 10 ^ 7 ≤ 3 ^ k * 25 * p3 * (p3 + 2)
      · exfalso
        have hp1k : 3 ^ k ≤ 3 ^ e1 := Nat.pow_le_pow_right (by decide) hke
        have hp2e : 25 ≤ 5 ^ e2 := by
          calc 25 = 5 ^ 2 := by decide
            _ ≤ 5 ^ e2 := Nat.pow_le_pow_right (by decide) he2
        have hp3e : p3 ≤ p3 ^ e3 := le_self_pow₀ hp3.pos (by omega)
        have hp4e : p3 + 2 ≤ p4 ^ e4 := le_trans hp4_step (le_self_pow₀ hp4.pos (by omega))
        have : 3 ^ k * 25 * p3 * (p3 + 2) ≤ 3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp1k hp2e) hp3e) hp4e
        omega
      · simp only [hbig, ↓reduceIte, Bool.and_eq_true] at h
        by_cases hkeq : k = e1
        · subst hkeq
          have h2' : checkD4E2 (3 ^ k) (powerSum 3 k) p3 15 (5 ^ 2) (powerSum 5 2) = true := by
            rw [show (5 : ℕ) ^ 2 = 25 by decide, show powerSum 5 2 = 31 by decide]; exact h.1
          exact haux2 _ _ 15 2 le_rfl he2 h2' hlt hs3_lt hs4_lt
        · have hnext : checkD4E1 p3 f (3 ^ (k + 1)) (powerSum 3 (k + 1)) = true := by
            rw [← (pow_succ 3 k).symm, ← (powerSum_succ_eq 3 k).symm]; exact h.2
          exact ih (k + 1) (by omega) (by omega) hnext
  have h1' : checkD4E1 p3 20 (3 ^ 2) (powerSum 3 2) = true := by
    rw [show (3 : ℕ) ^ 2 = 9 by decide, show powerSum 3 2 = 13 by decide]; exact h1
  exact haux1 20 2 le_rfl he1 h1'

/- Helper: in Part B (p3 in [11..53]), c4 always satisfies all 3 fresh_jump inequalities for p5 -/
set_option maxHeartbeats 800000 in
private lemma p5_fresh_jump_bound {n p3 p4 p5 p6 e1 e2 e3 e4 e5 e6 A : ℕ}
    (hn21 : n < 10 ^ 21) (ha : n.Abundant)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (he1 : 2 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hp3_in : p3 ∈ [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53])
    (hA68 : A ≤ 68)
    (hn : n = 3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6)
    (hc3_def : (3 ^ e1 * 5 ^ e2 * p3 ^ e3).Deficient)
    (hc4_def : (3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4).Deficient)
    (hc4_ge : 4500 ≤ 3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4)
    (hsp4_ge : 3000 ≤ ∑ d ∈ (3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4).properDivisors, d) :
    let c4 := 3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4
    p5 ≤ (∑ d ∈ c4.properDivisors, d) - 2 * A + 1 ∧
    2 * p5 ≤ (∑ d ∈ c4.divisors, d) - 2 * A + 1 ∧
    (2 * p5 ≤ (∑ d ∈ c4.properDivisors, d) - 2 * A + 1 ∨
      (2 * c4 - ∑ d ∈ c4.divisors, d) + 2 * A ≤ p5 + 1) := by
  intro c4
  set s4 := ∑ d ∈ c4.divisors, d
  set S0 := ∑ d ∈ c4.properDivisors, d
  have hS0 : s4 = S0 + c4 := Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hs4_lt : s4 < 2 * c4 := deficient_sum_divisors hc4_def
  have hp3_11 : 11 ≤ p3 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp3_in
    rcases hp3_in with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hp5_17 : 17 ≤ p5 := by
    have h4 : 13 ≤ p4 := next_prime_ge 12 13 hp4 (by omega) (by decide)
    exact next_prime_ge 14 17 hp5 (by omega) (by decide)
  have hp6_step : p5 + 2 ≤ p6 := odd_prime_step hp5 hp6 (by omega) h56
  have hcop_tail : c4.Coprime (p5 ^ e5 * p6 ^ e6) := by
    have hcop : ∀ a b : ℕ, a.Prime → b.Prime → a < b → a.Coprime b := fun a b ha hb hlt =>
      (ha.coprime_iff_not_dvd).mpr (fun hd => by have := (Nat.prime_dvd_prime_iff_eq ha hb).mp hd; omega)
    have h5 : c4.Coprime (p5 ^ e5) :=
      ((((hcop 3 p5 (by decide) hp5 (by omega)).pow _ _).mul_left
        ((hcop 5 p5 (by decide) hp5 (by omega)).pow _ _)).mul_left
        ((hcop p3 p5 hp3 hp5 (by omega)).pow _ _)).mul_left ((hcop p4 p5 hp4 hp5 h45).pow _ _)
    have h6 : c4.Coprime (p6 ^ e6) :=
      ((((hcop 3 p6 (by decide) hp6 (by omega)).pow _ _).mul_left
        ((hcop 5 p6 (by decide) hp6 (by omega)).pow _ _)).mul_left
        ((hcop p3 p6 hp3 hp6 (by omega)).pow _ _)).mul_left ((hcop p4 p6 hp4 hp6 (by omega)).pow _ _)
    exact h5.mul_right h6
  have hn_c4 : n = c4 * (p5 ^ e5 * p6 ^ e6) := by rw [hn]; dsimp only [c4]; ring
  have hceil : 2 * c4 * (p5 - 1) * (p5 + 1) < s4 * p5 * (p5 + 2) := by
    have h := ceil_bound_c4_tail ha hp5 hp6 h56 hcop_tail (rfl : ∑ d ∈ c4.divisors, d = s4) hn_c4
      (by omega : 2 ≤ p5) le_rfl (by omega : 2 ≤ p5 + 2) hp6_step
    simpa only [show p5 + 2 - 1 = p5 + 1 by omega] using h
  by_cases hp5_small : p5 ≤ 200
  · refine ⟨by omega, by omega, Or.inl (by omega)⟩
  · have hp5_201 : 201 ≤ p5 := by omega
    have hceil201 : 2 * c4 * 200 * 202 < s4 * 201 * 203 :=
      ceil_bound_c4_tail ha hp5 hp6 h56 hcop_tail (rfl : ∑ d ∈ c4.divisors, d = s4) hn_c4
        (by decide : 2 ≤ 201) hp5_201 (by decide : 2 ≤ 203) (by omega)
    have hratio : 198 * c4 < 100 * s4 := by omega
    have hS0_ge : 98 * c4 < 100 * S0 := by omega
    have hp5_le : p5 ≤ S0 - 2 * A + 1 := by
      by_contra! hgt
      have hp5_ge_09 : 9 * c4 < 10 * p5 := by omega
      have hp6_ge_09 : 9 * c4 < 10 * p6 := by omega
      have hc4_lt : c4 < 2 * 10 ^ 7 := by
        have hp5e : p5 ≤ p5 ^ e5 := le_self_pow₀ hp5.pos (by omega)
        have hp6e : p6 ≤ p6 ^ e6 := le_self_pow₀ hp6.pos (by omega)
        have hmul_le : c4 * p5 * p6 ≤ n := by
          rw [hn_c4]
          have : p5 * p6 ≤ p5 ^ e5 * p6 ^ e6 := Nat.mul_le_mul hp5e hp6e
          rw [mul_assoc]; exact Nat.mul_le_mul_left c4 this
        by_contra! hge
        have h1 : (9 * c4) * (9 * c4) < (10 * p5) * (10 * p6) :=
          Nat.mul_lt_mul'' hp5_ge_09 hp6_ge_09
        have h1' : 81 * c4 * c4 < 100 * (p5 * p6) := by linarith only [h1]
        have h2 : c4 * (81 * c4 * c4) < c4 * (100 * (p5 * p6)) :=
          Nat.mul_lt_mul_of_pos_left h1' (by omega)
        have h3 : 81 * (c4 * c4 * c4) < 100 * (c4 * p5 * p6) := by
          have ha1 : c4 * (81 * c4 * c4) = 81 * (c4 * c4 * c4) := by ring
          have ha2 : c4 * (100 * (p5 * p6)) = 100 * (c4 * p5 * p6) := by ring
          linarith only [h2, ha1, ha2]
        have h4 : (2 * 10 ^ 7) * (2 * 10 ^ 7) * (2 * 10 ^ 7) ≤ c4 * c4 * c4 :=
          Nat.mul_le_mul (Nat.mul_le_mul hge hge) hge
        have h5 : 100 * 10 ^ 21 ≤ 81 * ((2 * 10 ^ 7) * (2 * 10 ^ 7) * (2 * 10 ^ 7)) := by decide
        have h6 : 81 * ((2 * 10 ^ 7) * (2 * 10 ^ 7) * (2 * 10 ^ 7)) ≤ 81 * (c4 * c4 * c4) :=
          Nat.mul_le_mul_left 81 h4
        linarith only [h3, h5, h6, hmul_le, hn21]
      have hd4_5 : 5 ≤ 2 * c4 - s4 := by
        by_cases he2_1 : e2 = 1
        · have hs4_eq : s4 = powerSum 3 e1 * powerSum 5 1 * powerSum p3 e3 * powerSum p4 e4 :=
            sigma_eq_prod_four (by decide) (by decide) hp3 hp4 (by decide) (by omega) h34
              (by dsimp only [c4]; rw [he2_1])
          have h3s4 : 3 ∣ s4 := by
            rw [hs4_eq, show powerSum 5 1 = 6 by decide]
            exact ⟨powerSum 3 e1 * 2 * powerSum p3 e3 * powerSum p4 e4, by ring⟩
          have h2s4 : 2 ∣ s4 := by
            rw [hs4_eq, show powerSum 5 1 = 6 by decide]
            exact ⟨powerSum 3 e1 * 3 * powerSum p3 e3 * powerSum p4 e4, by ring⟩
          have h3c4 : 3 ∣ c4 := by
            dsimp only [c4]
            have h3e : 3 ∣ 3 ^ e1 := dvd_pow_self 3 (by omega)
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h3e _) _) _
          obtain ⟨a, ha'⟩ := h3c4; obtain ⟨b, hb'⟩ := h3s4; obtain ⟨r, hr'⟩ := h2s4
          omega
        · exact d4_ge_five_of_small hp3 hp4 h34 he1 (by omega) he3 he4 hp3_in hc3_def hc4_def hc4_lt
      set d4 := 2 * c4 - s4
      have h5p5 : 5 * p5 < 4 * c4 := by
        have hsm : s4 + d4 = 2 * c4 := by omega
        have hp5_sub : (p5 - 1) + 1 = p5 := by omega
        have hp5_sq : (p5 - 1) * (p5 + 1) + 1 = p5 * p5 := by nlinarith only [hp5_sub]
        have hceil' : 2 * c4 * (p5 * p5) - 2 * c4 < s4 * (p5 * (p5 + 2)) := by
          have ha1 : 2 * c4 * (p5 - 1) * (p5 + 1) + 2 * c4 = 2 * c4 * (p5 * p5) := by
            calc 2 * c4 * (p5 - 1) * (p5 + 1) + 2 * c4
                = 2 * c4 * ((p5 - 1) * (p5 + 1) + 1) := by ring
              _ = 2 * c4 * (p5 * p5) := by rw [hp5_sq]
          have ha2 : s4 * p5 * (p5 + 2) = s4 * (p5 * (p5 + 2)) := by ring
          omega
        have hstep : d4 * (p5 * (p5 + 2)) < 4 * c4 * p5 + 2 * c4 := by
          have ha3 : (s4 + d4) * (p5 * (p5 + 2)) = 2 * c4 * (p5 * p5) + 4 * c4 * p5 := by
            rw [hsm]; ring
          have ha4 : (s4 + d4) * (p5 * (p5 + 2)) = s4 * (p5 * (p5 + 2)) + d4 * (p5 * (p5 + 2)) := by ring
          have ha5 : 2 * c4 ≤ 2 * c4 * (p5 * p5) :=
            Nat.le_mul_of_pos_right _ (by nlinarith only [hp5_201])
          omega
        by_contra! hge
        have h1 : 5 * (p5 * (p5 + 2)) ≤ d4 * (p5 * (p5 + 2)) :=
          Nat.mul_le_mul_right _ hd4_5
        nlinarith only [hstep, h1, hge, hp5_201]
      omega
    refine ⟨hp5_le, by omega, ?_⟩
    by_cases h2p5 : 2 * p5 ≤ S0 - 2 * A + 1
    · exact Or.inl h2p5
    · right
      have h5p5_gt : 2 * c4 < 5 * p5 := by omega
      set d4 := 2 * c4 - s4
      have hd4_lt11 : d4 < 11 := by
        have hsm : s4 + d4 = 2 * c4 := by omega
        have hp5_sub : (p5 - 1) + 1 = p5 := by omega
        have hp5_sq : (p5 - 1) * (p5 + 1) + 1 = p5 * p5 := by nlinarith only [hp5_sub]
        have hceil' : 2 * c4 * (p5 * p5) - 2 * c4 < s4 * (p5 * (p5 + 2)) := by
          have ha1 : 2 * c4 * (p5 - 1) * (p5 + 1) + 2 * c4 = 2 * c4 * (p5 * p5) := by
            calc 2 * c4 * (p5 - 1) * (p5 + 1) + 2 * c4
                = 2 * c4 * ((p5 - 1) * (p5 + 1) + 1) := by ring
              _ = 2 * c4 * (p5 * p5) := by rw [hp5_sq]
          have ha2 : s4 * p5 * (p5 + 2) = s4 * (p5 * (p5 + 2)) := by ring
          omega
        have hstep : d4 * (p5 * (p5 + 2)) < 4 * c4 * p5 + 2 * c4 := by
          have ha3 : (s4 + d4) * (p5 * (p5 + 2)) = 2 * c4 * (p5 * p5) + 4 * c4 * p5 := by
            rw [hsm]; ring
          have ha4 : (s4 + d4) * (p5 * (p5 + 2)) = s4 * (p5 * (p5 + 2)) + d4 * (p5 * (p5 + 2)) := by ring
          have ha5 : 2 * c4 ≤ 2 * c4 * (p5 * p5) :=
            Nat.le_mul_of_pos_right _ (by nlinarith only [hp5_201])
          omega
        by_contra! hge
        have h1 : 11 * (p5 * (p5 + 2)) ≤ d4 * (p5 * (p5 + 2)) :=
          Nat.mul_le_mul_right _ hge
        nlinarith only [hstep, h1, h5p5_gt, hp5_201]
      omega

/- Unique-p6 helper for e6 >= 2 when 0 < delta < sm -/
private lemma unique_p6_ge2 {m sm p6 e6 : ℕ}
    (hp6 : p6.Prime) (he6 : 2 ≤ e6)
    (hsm_lt : sm < 2 * m)
    (hab : 2 * (m * p6 ^ e6) < sm * powerSum p6 e6)
    (hdelta_lt : sm * powerSum p6 e6 - 2 * (m * p6 ^ e6) < sm) :
    let d := 2 * m - sm
    sm % d ≠ 0 ∧ p6 = sm / d + 1 := by
  intro d
  have hd_pos : 0 < d := by omega
  have h1 : d * (p6 - 1) < sm := by
    have hps := powerSum_mul_sub_lt hp6.two_le e6
    have hm1 : 2 * (m * p6 ^ e6) * (p6 - 1) < sm * powerSum p6 e6 * (p6 - 1) :=
      Nat.mul_lt_mul_of_pos_right hab (by have := hp6.two_le; omega)
    have hm2 : sm * (powerSum p6 e6 * (p6 - 1)) < sm * p6 ^ (e6 + 1) :=
      Nat.mul_lt_mul_of_pos_left hps (by
        by_contra! h0
        have : sm = 0 := by omega
        subst this; simp at hab)
    have hpow : p6 ^ (e6 + 1) = p6 * p6 ^ e6 := pow_succ' p6 e6
    have hm3 : (2 * m * (p6 - 1)) * p6 ^ e6 < (sm * p6) * p6 ^ e6 := by nlinarith
    have hm4 : 2 * m * (p6 - 1) < sm * p6 := Nat.lt_of_mul_lt_mul_right hm3
    have h2m : 2 * m = sm + d := by omega
    have hp1 : (p6 - 1) + 1 = p6 := by have := hp6.two_le; omega
    nlinarith
  have h2 : sm < d * p6 := by
    by_contra! hle
    -- If d * p6 <= sm, then 2*m*p6 <= sm*(p6+1), so sm*powerSum p6 e6 - 2*m*p6^e6 >= sm!
    have h2m : 2 * m = sm + d := by omega
    have h2mp6 : 2 * m * p6 ≤ sm * (p6 + 1) := by nlinarith
    have hpow : p6 ^ e6 = p6 * p6 ^ (e6 - 1) := by
      cases e6 with
      | zero => omega
      | succ j => simp [pow_succ']
    have hps_ge : p6 ^ e6 + p6 ^ (e6 - 1) + 1 ≤ powerSum p6 e6 := by
      cases e6 with
      | zero => omega
      | succ j =>
        cases j with
        | zero => omega
        | succ r =>
          have h1' : powerSum p6 (r + 1 + 1) = powerSum p6 (r + 1) + p6 ^ (r + 1 + 1) := rfl
          have h2' : powerSum p6 (r + 1) = powerSum p6 r + p6 ^ (r + 1) := rfl
          have h3' : 1 ≤ powerSum p6 r := powerSum_pos p6 r
          have hsub : r + 1 + 1 - 1 = r + 1 := by omega
          rw [hsub]; omega
    have hmul : 2 * (m * p6 ^ e6) ≤ sm * (p6 ^ e6 + p6 ^ (e6 - 1)) := by
      calc 2 * (m * p6 ^ e6) = (2 * m * p6) * p6 ^ (e6 - 1) := by rw [hpow]; ring
        _ ≤ (sm * (p6 + 1)) * p6 ^ (e6 - 1) := Nat.mul_le_mul_right _ h2mp6
        _ = sm * (p6 ^ e6 + p6 ^ (e6 - 1)) := by rw [hpow]; ring
    have hmul2 : sm * (p6 ^ e6 + p6 ^ (e6 - 1)) + sm ≤ sm * powerSum p6 e6 := by
      calc sm * (p6 ^ e6 + p6 ^ (e6 - 1)) + sm = sm * (p6 ^ e6 + p6 ^ (e6 - 1) + 1) := by ring
        _ ≤ sm * powerSum p6 e6 := Nat.mul_le_mul_left sm hps_ge
    omega
  have hdm := Nat.div_add_mod sm d
  have hmlt := Nat.mod_lt sm hd_pos
  have hq_eq : sm / d = p6 - 1 := by
    have hp1 : (p6 - 1) + 1 = p6 := by have := hp6.two_le; omega
    have hlo : d * (p6 - 1) ≤ sm := h1.le
    have hhi : sm < d * ((p6 - 1) + 1) := by rw [hp1]; exact h2
    have h1' : p6 - 1 ≤ sm / d := (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm]; exact hlo)
    have h2' : sm / d < (p6 - 1) + 1 := (Nat.div_lt_iff_lt_mul hd_pos).mpr (by rw [mul_comm]; exact hhi)
    omega
  have hmod_ne : sm % d ≠ 0 := by
    intro h0
    rw [hq_eq, h0, add_zero] at hdm
    omega
  exact ⟨hmod_ne, by have := hp6.two_le; omega⟩

/- Checker 2: p3 = 29, e1 = 2, e2 >= 2, (p4, p5) in {(37,41),(37,43),(37,47),(41,43)}, 5 not | sigma(n) => delta != 36 -/
private def checkE6NotIn (m sm q : ℕ) (M : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pw, sp =>
    if 1000000000000000000000 ≤ m * pw then true
    else
      let nn := m * pw
      let sn := sm * sp
      (decide (sn ≤ 2 * nn) || decide (sn - 2 * nn ∉ M)) &&
        checkE6NotIn m sm q M fuel (pw * q) (1 + q * sp)

private lemma checkE6NotIn_sound {m sm q : ℕ} {M : List ℕ} {fuel e6 : ℕ}
    (hq : q.Prime) (he6 : 2 ≤ e6)
    (hchk : checkE6NotIn m sm q M fuel (q ^ 2) (powerSum q 2) = true)
    (hn21 : m * q ^ e6 < 10 ^ 21)
    (hab : 2 * (m * q ^ e6) < sm * powerSum q e6) :
    sm * powerSum q e6 - 2 * (m * q ^ e6) ∉ M := by
  have haux : ∀ fuel k, 2 ≤ k → k ≤ e6 →
      checkE6NotIn m sm q M fuel (q ^ k) (powerSum q k) = true →
      sm * powerSum q e6 - 2 * (m * q ^ e6) ∉ M := by
    intro fuel
    induction fuel with
    | zero => intro k _ _ h; simp [checkE6NotIn] at h
    | succ f ih =>
      intro k hk2 hke h
      simp only [checkE6NotIn] at h
      by_cases hbig : 1000000000000000000000 ≤ m * q ^ k
      · exfalso
        have : m * q ^ k ≤ m * q ^ e6 := Nat.mul_le_mul_left m (Nat.pow_le_pow_right hq.pos hke)
        omega
      · simp only [hbig, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
        by_cases hkeq : k = e6
        · subst hkeq
          rcases h.1 with hle | hnotM
          · omega
          · exact hnotM
        · have hnext : checkE6NotIn m sm q M f (q ^ (k + 1)) (powerSum q (k + 1)) = true := by
            rw [← (pow_succ q k).symm, ← (powerSum_succ_eq q k).symm]; exact h.2
          exact ih (k + 1) (by omega) (by omega) hnext
  exact haux fuel 2 le_rfl he6 hchk

private def checkLeafFast (m sm p5 A : ℕ) (M : List ℕ) : Bool :=
  if sm * (p5 + 2) ≤ 2 * m * (p5 + 1) then true
  else
    let d := 2 * m - sm
    if d < A then false
    else
      let r := sm % d
      if r < A && decide (r ∈ M) then false
      else if r = 0 then true
      else if 1000000000000000000000 ≤ m * (p5 + 2) * (p5 + 2) then true
      else
        let q := sm / d + 1
        if p5 < q && m * q * q < 1000000000000000000000 then
          checkE6NotIn m sm q M 25 (q * q) (1 + q + q * q)
        else true

private lemma checkLeafFast_sound {m sm p5 p6 e6 A : ℕ} {M : List ℕ}
    (hp6 : p6.Prime) (hp56 : p5 + 2 ≤ p6) (he6 : 1 ≤ e6)
    (hMlt : ∀ x ∈ M, x < A) (hA_le_sm : A ≤ sm)
    (hsm_lt : sm < 2 * m)
    (hn21 : m * p6 ^ e6 < 10 ^ 21)
    (hab : 2 * (m * p6 ^ e6) < sm * powerSum p6 e6)
    (hchk : checkLeafFast m sm p5 A M = true) :
    A ≤ 2 * m - sm ∧ sm * powerSum p6 e6 - 2 * (m * p6 ^ e6) ∉ M := by
  simp only [checkLeafFast] at hchk
  have hnot_sm : ¬ sm * (p5 + 2) ≤ 2 * m * (p5 + 1) := by
    have hps := powerSum_step_le_ceil (p := p6) (b := p5 + 2) (e := e6) (by omega) hp56
    have hsub : p5 + 2 - 1 = p5 + 1 := by omega
    rw [hsub] at hps
    have h1 : 2 * (m * p6 ^ e6) * (p5 + 1) < sm * powerSum p6 e6 * (p5 + 1) :=
      Nat.mul_lt_mul_of_pos_right hab (by omega)
    have h2 : sm * (powerSum p6 e6 * (p5 + 1)) ≤ sm * ((p5 + 2) * p6 ^ e6) :=
      Nat.mul_le_mul_left sm hps
    have h3 : (2 * m * (p5 + 1)) * p6 ^ e6 < (sm * (p5 + 2)) * p6 ^ e6 := by linarith
    have h4 := Nat.lt_of_mul_lt_mul_right h3
    omega
  simp only [hnot_sm, ↓reduceIte] at hchk
  set d := 2 * m - sm
  have hd_ge : A ≤ d := by
    by_contra! hlt
    simp [hlt] at hchk
  have hnot_lt : ¬ d < A := by omega
  simp only [hnot_lt, ↓reduceIte] at hchk
  have hrM : sm % d ∉ M := by
    intro hmem
    have hltA : sm % d < A := hMlt _ hmem
    have hb : (decide (sm % d < A) && decide (sm % d ∈ M)) = true := by simp [hltA, hmem]
    rw [if_pos hb] at hchk; cases hchk
  have hnot_rm : ¬ (decide (sm % d < A) && decide (sm % d ∈ M)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; intro h; exact hrM h.2
  rw [if_neg hnot_rm] at hchk
  refine ⟨hd_ge, ?_⟩
  intro hdelta_mem
  have hdelta_ltA : sm * powerSum p6 e6 - 2 * (m * p6 ^ e6) < A := hMlt _ hdelta_mem
  by_cases he6_1 : e6 = 1
  · subst he6_1
    have hps1 : powerSum p6 1 = 1 + p6 := by simp [powerSum]
    rw [pow_one, hps1] at hab hdelta_mem hdelta_ltA
    have hdelta_eq : sm * (1 + p6) - 2 * (m * p6) = sm - d * p6 := by
      have h2m : 2 * m = sm + d := by omega
      have h1 : sm * (1 + p6) = sm + sm * p6 := by ring
      have h2 : 2 * (m * p6) = sm * p6 + d * p6 := by
        calc 2 * (m * p6) = (2 * m) * p6 := by ring
          _ = (sm + d) * p6 := by rw [h2m]
          _ = sm * p6 + d * p6 := by ring
      omega
    rw [hdelta_eq] at hdelta_mem hdelta_ltA
    have hdp6_lt : d * p6 < sm := by
      have h2m : 2 * m = sm + d := by omega
      have h1 : sm * (1 + p6) = sm + sm * p6 := by ring
      have h2 : 2 * (m * p6) = sm * p6 + d * p6 := by
        calc 2 * (m * p6) = (2 * m) * p6 := by ring
          _ = (sm + d) * p6 := by rw [h2m]
          _ = sm * p6 + d * p6 := by ring
      omega
    have hmod_eq : sm % d = sm - d * p6 := by
      have hsub : sm = d * p6 + (sm - d * p6) := by omega
      conv_lhs => rw [hsub]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [← hmod_eq] at hdelta_mem
    exact hrM hdelta_mem
  · have he6_2 : 2 ≤ e6 := by omega
    obtain ⟨hmod_ne, hp6_eq⟩ := unique_p6_ge2 hp6 he6_2 hsm_lt hab (by omega)
    change sm % d ≠ 0 at hmod_ne
    simp only [hmod_ne, ↓reduceIte] at hchk
    have hm_q2 : m * p6 * p6 < 1000000000000000000000 := by
      have hle : p6 * p6 ≤ p6 ^ e6 := by
        rw [← sq]; exact Nat.pow_le_pow_right hp6.pos he6_2
      have : m * p6 * p6 ≤ m * p6 ^ e6 := by rw [mul_assoc]; exact Nat.mul_le_mul_left m hle
      omega
    have hnot_sq : ¬ 1000000000000000000000 ≤ m * (p5 + 2) * (p5 + 2) := by
      have hle : (p5 + 2) * (p5 + 2) ≤ p6 * p6 := Nat.mul_le_mul hp56 hp56
      have : m * (p5 + 2) * (p5 + 2) ≤ m * p6 * p6 := by
        rw [mul_assoc, mul_assoc]; exact Nat.mul_le_mul_left m hle
      omega
    rw [if_neg hnot_sq] at hchk
    have hcond_b : (decide (p5 < sm / d + 1) && decide (m * (sm / d + 1) * (sm / d + 1) < 1000000000000000000000)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      rw [← hp6_eq]; exact ⟨by omega, hm_q2⟩
    rw [if_pos hcond_b] at hchk
    rw [← hp6_eq] at hchk
    have hchk' : checkE6NotIn m sm p6 M 25 (p6 ^ 2) (powerSum p6 2) = true := by
      have h1 : p6 ^ 2 = p6 * p6 := sq p6
      have h2 : powerSum p6 2 = 1 + p6 + p6 * p6 := by simp [powerSum, sq]
      rw [h1, h2]; exact hchk
    exact checkE6NotIn_sound hp6 he6_2 hchk' hn21 hab hdelta_mem

private def checkP29E5 (c4 s4 p5 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pw5, sp5 =>
    let m := c4 * pw5
    if 10 ^ 21 ≤ m * (p5 + 2) then true
    else
      let sm := s4 * sp5
      if 2 * m ≤ sm then true
      else
        (decide (sp5 % 5 = 0) || checkLeafFast m sm p5 37 [36]) &&
          checkP29E5 c4 s4 p5 fuel (pw5 * p5) (1 + p5 * sp5)

private def checkP29E4 (c3 s3 p4 p5 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pw4, sp4 =>
    let c4 := c3 * pw4
    if 10 ^ 21 ≤ c4 * p5 * (p5 + 2) then true
    else
      let s4 := s3 * sp4
      (decide (sp4 % 5 = 0) || checkP29E5 c4 s4 p5 15 p5 (1 + p5)) &&
        checkP29E4 c3 s3 p4 p5 fuel (pw4 * p4) (1 + p4 * sp4)

private def checkP29E3 (c2 s2 p4 p5 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pw3, sp3 =>
    let c3 := c2 * pw3
    if 10 ^ 21 ≤ c3 * p4 * p5 * (p5 + 2) then true
    else
      let s3 := s2 * sp3
      (decide (sp3 % 5 = 0) || checkP29E4 c3 s3 p4 p5 15 p4 (1 + p4)) &&
        checkP29E3 c2 s2 p4 p5 fuel (pw3 * 29) (1 + 29 * sp3)

private def checkP29E2 (p4 p5 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pw2, sp2 =>
    let c2 := 9 * pw2
    if 10 ^ 21 ≤ c2 * 29 * p4 * p5 * (p5 + 2) then true
    else
      let s2 := 13 * sp2
      checkP29E3 c2 s2 p4 p5 15 29 30 &&
        checkP29E2 p4 p5 fuel (pw2 * 5) (1 + 5 * sp2)

private def checkP29All : Bool :=
  [(37, 41), (37, 43), (37, 47), (41, 43)].all (fun (p4, p5) => checkP29E2 p4 p5 25 25 31)

private lemma p29_all_chk : checkP29All = true := by decide +kernel

private lemma p29_delta_ne_36 {n p4 p5 p6 e2 e3 e4 e5 e6 : ℕ}
    (hn21 : n < 10 ^ 21) (ha : n.Abundant)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h45 : p4 < p5) (h56 : p5 < p6)
    (he2 : 2 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hp45 : (p4 = 37 ∧ (p5 = 41 ∨ p5 = 43 ∨ p5 = 47)) ∨ (p4 = 41 ∧ p5 = 43))
    (hn : n = 3 ^ 2 * 5 ^ e2 * 29 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6)
    (hdef_m : (3 ^ 2 * 5 ^ e2 * 29 ^ e3 * p4 ^ e4 * p5 ^ e5).Deficient) :
    (∑ d ∈ n.divisors, d) - 2 * n ≠ 36 := by
  have hp29_lt : 29 < p4 := by rcases hp45 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have hsn_eq : ∑ d ∈ n.divisors, d =
      13 * powerSum 5 e2 * powerSum 29 e3 * powerSum p4 e4 * powerSum p5 e5 * powerSum p6 e6 := by
    have h := sigma_eq_prod_six (by decide) (by decide) (by decide) hp4 hp5 hp6
      (by decide) (by decide) hp29_lt h45 h56 hn
    rw [show powerSum 3 2 = 13 by decide] at h; exact h
  have h5n : 5 ∣ n := by
    rw [hn]
    have h5e : 5 ∣ 5 ^ e2 := dvd_pow_self 5 (by omega)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h5e _) _) _) _) _
  by_cases h5sig : 5 ∣ ∑ d ∈ n.divisors, d
  · intro heq36
    have hgt : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
    obtain ⟨a, ha'⟩ := h5n; obtain ⟨b, hb'⟩ := h5sig; omega
  · have hnd3 : powerSum 29 e3 % 5 ≠ 0 := fun h0 => h5sig (by
      rw [hsn_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _) _) _)
    have hnd4 : powerSum p4 e4 % 5 ≠ 0 := fun h0 => h5sig (by
      rw [hsn_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _) _)
    have hnd5 : powerSum p5 e5 % 5 ≠ 0 := fun h0 => h5sig (by
      rw [hsn_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _)
    have hpair : (p4, p5) ∈ ([(37, 41), (37, 43), (37, 47), (41, 43)] : List (ℕ × ℕ)) := by
      rcases hp45 with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    have hall := p29_all_chk
    simp only [checkP29All, List.all_eq_true] at hall
    have hchk2 := hall (p4, p5) hpair
    have hp6_step : p5 + 2 ≤ p6 := odd_prime_step hp5 hp6 (by rcases hp45 with ⟨_, rfl | rfl | rfl⟩ | ⟨_, rfl⟩ <;> omega) h56
    have hp6e : p5 + 2 ≤ p6 ^ e6 := le_trans hp6_step (le_self_pow₀ hp6.pos (by omega))
    have hm_lt : 3 ^ 2 * 5 ^ e2 * 29 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 < 10 ^ 21 := by rw [← hn]; exact hn21
    have hsm_eq : ∑ d ∈ (3 ^ 2 * 5 ^ e2 * 29 ^ e3 * p4 ^ e4 * p5 ^ e5).divisors, d =
        13 * powerSum 5 e2 * powerSum 29 e3 * powerSum p4 e4 * powerSum p5 e5 := by
      have h := sigma_eq_prod_five (p1 := 3) (p2 := 5) (p3 := 29) (p4 := p4) (p5 := p5)
        (by decide) (by decide) (by decide) hp4 hp5
        (by decide) (by decide) hp29_lt h45 (rfl : 3 ^ 2 * 5 ^ e2 * 29 ^ e3 * p4 ^ e4 * p5 ^ e5 = _)
      rw [show powerSum 3 2 = 13 by decide] at h; exact h
    have hsm_lt : 13 * powerSum 5 e2 * powerSum 29 e3 * powerSum p4 e4 * powerSum p5 e5 <
        2 * (3 ^ 2 * 5 ^ e2 * 29 ^ e3 * p4 ^ e4 * p5 ^ e5) := by
      rw [← hsm_eq]; exact deficient_sum_divisors hdef_m
    have hab' : 2 * (3 ^ 2 * 5 ^ e2 * 29 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) <
        13 * powerSum 5 e2 * powerSum 29 e3 * powerSum p4 e4 * powerSum p5 e5 * powerSum p6 e6 := by
      have hgt := Nat.abundant_iff_sum_divisors.mp ha; rw [hsn_eq] at hgt; rw [← hn]; exact hgt
    have h37_sm : 37 ≤ 13 * powerSum 5 e2 * powerSum 29 e3 * powerSum p4 e4 * powerSum p5 e5 := by
      have h1 : 31 ≤ powerSum 5 e2 := by
        have := powerSum_ratio_mono (p := 5) he2
        have h31 : powerSum 5 2 = 31 := by decide
        have h25 : (5 : ℕ) ^ 2 = 25 := by decide
        have h5e : 25 ≤ 5 ^ e2 := by rw [← h25]; exact Nat.pow_le_pow_right (by decide) he2
        nlinarith
      have h2 : 1 ≤ powerSum 29 e3 := powerSum_pos 29 e3
      have h3 : 1 ≤ powerSum p4 e4 := powerSum_pos p4 e4
      have h4 : 1 ≤ powerSum p5 e5 := powerSum_pos p5 e5
      have hp1 : 1 ≤ powerSum 29 e3 * powerSum p4 e4 * powerSum p5 e5 :=
        Nat.mul_pos (Nat.mul_pos h2 h3) h4
      nlinarith
    have haux5 : ∀ c4 s4 fuel k, k ≤ e5 →
        checkP29E5 c4 s4 p5 fuel (p5 ^ k) (powerSum p5 k) = true →
        c4 * p5 ^ e5 * p6 ^ e6 < 10 ^ 21 →
        s4 * powerSum p5 e5 < 2 * (c4 * p5 ^ e5) →
        37 ≤ s4 * powerSum p5 e5 →
        2 * (c4 * p5 ^ e5 * p6 ^ e6) < s4 * powerSum p5 e5 * powerSum p6 e6 →
        s4 * powerSum p5 e5 * powerSum p6 e6 - 2 * (c4 * p5 ^ e5 * p6 ^ e6) ∉ ([36] : List ℕ) := by
      intro c4 s4 fuel
      induction fuel with
      | zero => intro k _ h; simp [checkP29E5] at h
      | succ f ih =>
        intro k hke h hlt' hsm' h37' hab''
        simp only [checkP29E5] at h
        by_cases hbig : 10 ^ 21 ≤ c4 * p5 ^ k * (p5 + 2)
        · exfalso
          have : c4 * p5 ^ k * (p5 + 2) ≤ c4 * p5 ^ e5 * p6 ^ e6 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left c4 (Nat.pow_le_pow_right hp5.pos hke)) hp6e
          omega
        · simp only [hbig, ↓reduceIte] at h
          by_cases hge : 2 * (c4 * p5 ^ k) ≤ s4 * powerSum p5 k
          · exfalso
            have hmono := powerSum_ratio_mono (p := p5) hke
            have h1 : 2 * (c4 * p5 ^ k) * p5 ^ e5 ≤ s4 * powerSum p5 k * p5 ^ e5 :=
              Nat.mul_le_mul_right _ hge
            have h2 : s4 * (powerSum p5 k * p5 ^ e5) ≤ s4 * (powerSum p5 e5 * p5 ^ k) :=
              Nat.mul_le_mul_left s4 hmono
            have h3 : s4 * powerSum p5 e5 * p5 ^ k < 2 * (c4 * p5 ^ e5) * p5 ^ k :=
              Nat.mul_lt_mul_of_pos_right hsm' (pow_pos hp5.pos k)
            linarith
          · simp only [hge, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
            by_cases hkeq : k = e5
            · subst hkeq
              rcases h.1 with h0 | hleaf
              · exact absurd h0 hnd5
              · exact (checkLeafFast_sound hp6 hp6_step he6 (by simp) h37' hsm' hlt' hab'' hleaf).2
            · have hnext : checkP29E5 c4 s4 p5 f (p5 ^ (k + 1)) (powerSum p5 (k + 1)) = true := by
                rw [← (pow_succ p5 k).symm, ← (powerSum_succ_eq p5 k).symm]; exact h.2
              exact ih (k + 1) (by omega) hnext hlt' hsm' h37' hab''
    have haux4 : ∀ c3 s3 fuel k, k ≤ e4 →
        checkP29E4 c3 s3 p4 p5 fuel (p4 ^ k) (powerSum p4 k) = true →
        c3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 < 10 ^ 21 →
        s3 * powerSum p4 e4 * powerSum p5 e5 < 2 * (c3 * p4 ^ e4 * p5 ^ e5) →
        37 ≤ s3 * powerSum p4 e4 * powerSum p5 e5 →
        2 * (c3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) < s3 * powerSum p4 e4 * powerSum p5 e5 * powerSum p6 e6 →
        s3 * powerSum p4 e4 * powerSum p5 e5 * powerSum p6 e6 -
          2 * (c3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) ∉ ([36] : List ℕ) := by
      intro c3 s3 fuel
      induction fuel with
      | zero => intro k _ h; simp [checkP29E4] at h
      | succ f ih =>
        intro k hke h hlt' hsm' h37' hab''
        simp only [checkP29E4] at h
        by_cases hbig : 10 ^ 21 ≤ c3 * p4 ^ k * p5 * (p5 + 2)
        · exfalso
          have : c3 * p4 ^ k * p5 * (p5 + 2) ≤ c3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left c3 (Nat.pow_le_pow_right hp4.pos hke))
              (le_self_pow₀ hp5.pos (by omega))) hp6e
          omega
        · simp only [hbig, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
          by_cases hkeq : k = e4
          · subst hkeq
            rcases h.1 with h0 | h5'
            · exact absurd h0 hnd4
            · have h5'' : checkP29E5 (c3 * p4 ^ k) (s3 * powerSum p4 k) p5 15 (p5 ^ 1) (powerSum p5 1) = true := by
                rw [pow_one, show powerSum p5 1 = 1 + p5 by simp [powerSum]]; exact h5'
              exact haux5 _ _ 15 1 he5 h5'' hlt' hsm' h37' hab''
          · have hnext : checkP29E4 c3 s3 p4 p5 f (p4 ^ (k + 1)) (powerSum p4 (k + 1)) = true := by
              rw [← (pow_succ p4 k).symm, ← (powerSum_succ_eq p4 k).symm]; exact h.2
            exact ih (k + 1) (by omega) hnext hlt' hsm' h37' hab''
    have haux3 : ∀ c2 s2 fuel k, k ≤ e3 →
        checkP29E3 c2 s2 p4 p5 fuel (29 ^ k) (powerSum 29 k) = true →
        c2 * 29 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 < 10 ^ 21 →
        s2 * powerSum 29 e3 * powerSum p4 e4 * powerSum p5 e5 < 2 * (c2 * 29 ^ e3 * p4 ^ e4 * p5 ^ e5) →
        37 ≤ s2 * powerSum 29 e3 * powerSum p4 e4 * powerSum p5 e5 →
        2 * (c2 * 29 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) <
          s2 * powerSum 29 e3 * powerSum p4 e4 * powerSum p5 e5 * powerSum p6 e6 →
        s2 * powerSum 29 e3 * powerSum p4 e4 * powerSum p5 e5 * powerSum p6 e6 -
          2 * (c2 * 29 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) ∉ ([36] : List ℕ) := by
      intro c2 s2 fuel
      induction fuel with
      | zero => intro k _ h; simp [checkP29E3] at h
      | succ f ih =>
        intro k hke h hlt' hsm' h37' hab''
        simp only [checkP29E3] at h
        by_cases hbig : 10 ^ 21 ≤ c2 * 29 ^ k * p4 * p5 * (p5 + 2)
        · exfalso
          have : c2 * 29 ^ k * p4 * p5 * (p5 + 2) ≤ c2 * 29 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left c2
              (Nat.pow_le_pow_right (by decide) hke)) (le_self_pow₀ hp4.pos (by omega)))
              (le_self_pow₀ hp5.pos (by omega))) hp6e
          omega
        · simp only [hbig, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
          by_cases hkeq : k = e3
          · subst hkeq
            rcases h.1 with h0 | h4'
            · exact absurd h0 hnd3
            · have h4'' : checkP29E4 (c2 * 29 ^ k) (s2 * powerSum 29 k) p4 p5 15 (p4 ^ 1) (powerSum p4 1) = true := by
                rw [pow_one, show powerSum p4 1 = 1 + p4 by simp [powerSum]]; exact h4'
              exact haux4 _ _ 15 1 he4 h4'' hlt' hsm' h37' hab''
          · have hnext : checkP29E3 c2 s2 p4 p5 f (29 ^ (k + 1)) (powerSum 29 (k + 1)) = true := by
              rw [← (pow_succ 29 k).symm, ← (powerSum_succ_eq 29 k).symm]; exact h.2
            exact ih (k + 1) (by omega) hnext hlt' hsm' h37' hab''
    have haux2 : ∀ fuel k, 2 ≤ k → k ≤ e2 →
        checkP29E2 p4 p5 fuel (5 ^ k) (powerSum 5 k) = true →
        13 * powerSum 5 e2 * powerSum 29 e3 * powerSum p4 e4 * powerSum p5 e5 * powerSum p6 e6 -
          2 * (9 * 5 ^ e2 * 29 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) ∉ ([36] : List ℕ) := by
      intro fuel
      induction fuel with
      | zero => intro k _ _ h; simp [checkP29E2] at h
      | succ f ih =>
        intro k hk2 hke h
        simp only [checkP29E2] at h
        by_cases hbig : 10 ^ 21 ≤ 9 * 5 ^ k * 29 * p4 * p5 * (p5 + 2)
        · exfalso
          have : 9 * 5 ^ k * 29 * p4 * p5 * (p5 + 2) ≤ 9 * 5 ^ e2 * 29 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide) hke))
              (le_self_pow₀ (by decide) (by omega))) (le_self_pow₀ hp4.pos (by omega)))
              (le_self_pow₀ hp5.pos (by omega))) hp6e
          have : 9 * 5 ^ e2 * 29 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 = n := by rw [hn]; norm_num
          omega
        · simp only [hbig, ↓reduceIte, Bool.and_eq_true] at h
          by_cases hkeq : k = e2
          · subst hkeq
            have h3'' : checkP29E3 (9 * 5 ^ k) (13 * powerSum 5 k) p4 p5 15 (29 ^ 1) (powerSum 29 1) = true := by
              rw [pow_one, show powerSum 29 1 = 30 by decide]; exact h.1
            have h9 : (3 : ℕ) ^ 2 = 9 := by decide
            rw [h9] at hm_lt hsm_lt hab'
            exact haux3 _ _ 15 1 he3 h3'' hm_lt hsm_lt h37_sm hab'
          · have hnext : checkP29E2 p4 p5 f (5 ^ (k + 1)) (powerSum 5 (k + 1)) = true := by
              rw [← (pow_succ 5 k).symm, ← (powerSum_succ_eq 5 k).symm]; exact h.2
            exact ih (k + 1) (by omega) (by omega) hnext
    have hchk2' : checkP29E2 p4 p5 25 (5 ^ 2) (powerSum 5 2) = true := by
      rw [show (5 : ℕ) ^ 2 = 25 by decide, show powerSum 5 2 = 31 by decide]; exact hchk2
    have hnotmem := haux2 25 2 le_rfl he2 hchk2'
    rw [hsn_eq]
    have h9 : 9 * 5 ^ e2 * 29 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 = n := by rw [hn]; norm_num
    rw [h9] at hnotmem
    intro heq36
    exact hnotmem (by simp [heq36])

/- Checker 3: Unified 3 not | sigma(m) and 5 not | sigma(m) branch-and-bound with M35 = [2, 7, 11, 22, 67], A = 68 -/
private def M35 : List ℕ := [2, 7, 11, 22, 67]

private def isInM35 (r : ℕ) : Bool :=
  Nat.beq r 2 || Nat.beq r 7 || Nat.beq r 11 || Nat.beq r 22 || Nat.beq r 67

private lemma isInM35_iff (r : ℕ) : isInM35 r = true ↔ r ∈ M35 := by
  simp [isInM35, M35, or_assoc]

private def gcdOk35 (g : ℕ) : Bool :=
  Nat.ble 3 g &&
  !(Nat.beq (2 % g) 0) && !(Nat.beq (7 % g) 0) &&
  !(Nat.beq (11 % g) 0) && !(Nat.beq (22 % g) 0) && !(Nat.beq (67 % g) 0)

private lemma gcdOk35_sound {g sm m sn n : ℕ}
    (hg_sm : g ∣ sm) (hg_2m : g ∣ 2 * m) (hsm_lt : sm < 2 * m)
    (hg_sn : g ∣ sn) (hg_2n : g ∣ 2 * n)
    (hok : gcdOk35 g = true) :
    3 ≤ 2 * m - sm ∧ sn - 2 * n ∉ M35 := by
  simp only [gcdOk35, Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq] at hok
  have h3g : 3 ≤ g := hok.1.1.1.1.1
  have hd_dvd : g ∣ 2 * m - sm := Nat.dvd_sub hg_2m hg_sm
  have hd_ge : 3 ≤ 2 * m - sm := le_trans h3g (Nat.le_of_dvd (by omega) hd_dvd)
  refine ⟨hd_ge, ?_⟩
  intro hmem
  have hmod0 : (sn - 2 * n) % g = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_sub hg_sn hg_2n)
  simp only [M35, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h
  · have hne : 2 % g ≠ 0 := fun h0 => by have := hok.1.1.1.1.2; rw [h0] at this; cases this
    exact hne (h ▸ hmod0)
  · have hne : 7 % g ≠ 0 := fun h0 => by have := hok.1.1.1.2; rw [h0] at this; cases this
    exact hne (h ▸ hmod0)
  · have hne : 11 % g ≠ 0 := fun h0 => by have := hok.1.1.2; rw [h0] at this; cases this
    exact hne (h ▸ hmod0)
  · have hne : 22 % g ≠ 0 := fun h0 => by have := hok.1.2; rw [h0] at this; cases this
    exact hne (h ▸ hmod0)
  · have hne : 67 % g ≠ 0 := fun h0 => by have := hok.2; rw [h0] at this; cases this
    exact hne (h ▸ hmod0)

private def checkE6NotIn35 (m sm q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pw, sp =>
    if Nat.ble 1000000000000000000000 (m * pw) then true
    else
      let nn := m * pw
      let sn := sm * sp
      (Nat.ble sn (2 * nn) || !isInM35 (sn - 2 * nn)) &&
        checkE6NotIn35 m sm q fuel (pw * q) (1 + q * sp)

private lemma checkE6NotIn35_sound {m sm q fuel e6 : ℕ}
    (hq : q.Prime) (he6 : 2 ≤ e6)
    (hchk : checkE6NotIn35 m sm q fuel (q ^ 2) (powerSum q 2) = true)
    (hn21 : m * q ^ e6 < 10 ^ 21)
    (hab : 2 * (m * q ^ e6) < sm * powerSum q e6) :
    sm * powerSum q e6 - 2 * (m * q ^ e6) ∉ M35 := by
  have haux : ∀ fuel k, 2 ≤ k → k ≤ e6 →
      checkE6NotIn35 m sm q fuel (q ^ k) (powerSum q k) = true →
      sm * powerSum q e6 - 2 * (m * q ^ e6) ∉ M35 := by
    intro fuel
    induction fuel with
    | zero => intro k _ _ h; simp [checkE6NotIn35] at h
    | succ f ih =>
      intro k hk2 hke h
      simp only [checkE6NotIn35] at h
      by_cases hbig : Nat.ble 1000000000000000000000 (m * q ^ k) = true
      · rw [Nat.ble_eq] at hbig
        have : m * q ^ k ≤ m * q ^ e6 := Nat.mul_le_mul_left m (Nat.pow_le_pow_right hq.pos hke)
        omega
      · simp only [hbig, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
          Bool.not_eq_true', Nat.ble_eq] at h
        by_cases hkeq : k = e6
        · subst hkeq
          rcases h.1 with hle | hnotM
          · omega
          · intro hmem; have := (isInM35_iff _).mpr hmem; rw [hnotM] at this; cases this
        · have hnext : checkE6NotIn35 m sm q f (q ^ (k + 1)) (powerSum q (k + 1)) = true := by
            rw [← (pow_succ q k).symm, ← (powerSum_succ_eq q k).symm]; exact h.2
          exact ih (k + 1) (by omega) (by omega) hnext
  exact haux fuel 2 le_rfl he6 hchk

private def checkLeafFast35 (m sm p5 : ℕ) : Bool :=
  if Nat.ble (sm * (p5 + 2)) (2 * m * (p5 + 1)) then true
  else
    let d := 2 * m - sm
    if Nat.ble d 67 then false
    else
      let r := sm % d
      if Nat.ble r 67 && isInM35 r then false
      else if Nat.beq r 0 then true
      else if Nat.ble 1000000000000000000000 (m * (p5 + 2) * (p5 + 2)) then true
      else
        let q := sm / d + 1
        if Nat.ble (p5 + 1) q && Nat.ble (m * q * q + 1) 1000000000000000000000 then
          checkE6NotIn35 m sm q 25 (q * q) (1 + q + q * q)
        else true

private lemma checkLeafFast35_sound {m sm p5 p6 e6 : ℕ}
    (hp6 : p6.Prime) (hp56 : p5 + 2 ≤ p6) (he6 : 1 ≤ e6)
    (h68_le_sm : 68 ≤ sm) (hsm_lt : sm < 2 * m)
    (hn21 : m * p6 ^ e6 < 10 ^ 21)
    (hab : 2 * (m * p6 ^ e6) < sm * powerSum p6 e6)
    (hchk : checkLeafFast35 m sm p5 = true) :
    3 ≤ 2 * m - sm ∧ sm * powerSum p6 e6 - 2 * (m * p6 ^ e6) ∉ M35 := by
  simp only [checkLeafFast35] at hchk
  have hnot_sm : ¬ Nat.ble (sm * (p5 + 2)) (2 * m * (p5 + 1)) = true := by
    rw [Nat.ble_eq]
    have hps := powerSum_step_le_ceil (p := p6) (b := p5 + 2) (e := e6) (by omega) hp56
    have hsub : p5 + 2 - 1 = p5 + 1 := by omega
    rw [hsub] at hps
    have h1 : 2 * (m * p6 ^ e6) * (p5 + 1) < sm * powerSum p6 e6 * (p5 + 1) :=
      Nat.mul_lt_mul_of_pos_right hab (by omega)
    have h2 : sm * (powerSum p6 e6 * (p5 + 1)) ≤ sm * ((p5 + 2) * p6 ^ e6) :=
      Nat.mul_le_mul_left sm hps
    have h3 : (2 * m * (p5 + 1)) * p6 ^ e6 < (sm * (p5 + 2)) * p6 ^ e6 := by linarith
    have h4 := Nat.lt_of_mul_lt_mul_right h3
    omega
  rw [if_neg hnot_sm] at hchk
  set d := 2 * m - sm
  have hd_ge68 : 68 ≤ d := by
    by_contra! hlt
    have hb : Nat.ble d 67 = true := Nat.ble_eq.mpr (by omega)
    rw [if_pos hb] at hchk; cases hchk
  have hnot_d : ¬ Nat.ble d 67 = true := by rw [Nat.ble_eq]; omega
  rw [if_neg hnot_d] at hchk
  have hrM : sm % d ∉ M35 := by
    intro hmem
    have hlt68 : sm % d ≤ 67 := by
      simp only [M35, List.mem_cons, List.not_mem_nil, or_false] at hmem; omega
    have hb : (Nat.ble (sm % d) 67 && isInM35 (sm % d)) = true := by
      rw [Bool.and_eq_true, Nat.ble_eq, isInM35_iff]; exact ⟨hlt68, hmem⟩
    rw [if_pos hb] at hchk; cases hchk
  have hnot_rm : ¬ (Nat.ble (sm % d) 67 && isInM35 (sm % d)) = true := by
    rw [Bool.and_eq_true, Nat.ble_eq, isInM35_iff]; intro h; exact hrM h.2
  rw [if_neg hnot_rm] at hchk
  refine ⟨by omega, ?_⟩
  intro hdelta_mem
  have hdelta_lt68 : sm * powerSum p6 e6 - 2 * (m * p6 ^ e6) < 68 := by
    simp only [M35, List.mem_cons, List.not_mem_nil, or_false] at hdelta_mem; omega
  by_cases he6_1 : e6 = 1
  · subst he6_1
    have hps1 : powerSum p6 1 = 1 + p6 := by simp [powerSum]
    rw [pow_one, hps1] at hab hdelta_mem hdelta_lt68
    have h2m : 2 * m = sm + d := by omega
    have h1 : sm * (1 + p6) = sm + sm * p6 := by ring
    have h2 : 2 * (m * p6) = sm * p6 + d * p6 := by
      calc 2 * (m * p6) = (2 * m) * p6 := by ring
        _ = (sm + d) * p6 := by rw [h2m]
        _ = sm * p6 + d * p6 := by ring
    have hdelta_eq : sm * (1 + p6) - 2 * (m * p6) = sm - d * p6 := by omega
    rw [hdelta_eq] at hdelta_mem hdelta_lt68
    have hdp6_lt : d * p6 < sm := by omega
    have hmod_eq : sm % d = sm - d * p6 := by
      have hsub : sm = d * p6 + (sm - d * p6) := by omega
      conv_lhs => rw [hsub]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [← hmod_eq] at hdelta_mem
    exact hrM hdelta_mem
  · have he6_2 : 2 ≤ e6 := by omega
    obtain ⟨hmod_ne, hp6_eq⟩ := unique_p6_ge2 hp6 he6_2 hsm_lt hab (by omega)
    have hnot_r0 : ¬ Nat.beq (sm % d) 0 = true := by rw [Nat.beq_eq]; exact hmod_ne
    rw [if_neg hnot_r0] at hchk
    have hm_q2 : m * p6 * p6 < 1000000000000000000000 := by
      have hle : p6 * p6 ≤ p6 ^ e6 := by rw [← sq]; exact Nat.pow_le_pow_right hp6.pos he6_2
      have : m * p6 * p6 ≤ m * p6 ^ e6 := by rw [mul_assoc]; exact Nat.mul_le_mul_left m hle
      omega
    have hnot_sq : ¬ Nat.ble 1000000000000000000000 (m * (p5 + 2) * (p5 + 2)) = true := by
      rw [Nat.ble_eq]
      have hle : (p5 + 2) * (p5 + 2) ≤ p6 * p6 := Nat.mul_le_mul hp56 hp56
      have : m * (p5 + 2) * (p5 + 2) ≤ m * p6 * p6 := by
        rw [mul_assoc, mul_assoc]; exact Nat.mul_le_mul_left m hle
      omega
    rw [if_neg hnot_sq] at hchk
    have hcond_b : (Nat.ble (p5 + 1) (sm / d + 1) &&
        Nat.ble (m * (sm / d + 1) * (sm / d + 1) + 1) 1000000000000000000000) = true := by
      rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq, ← hp6_eq]
      exact ⟨by omega, by omega⟩
    rw [if_pos hcond_b] at hchk
    rw [← hp6_eq] at hchk
    have hchk' : checkE6NotIn35 m sm p6 25 (p6 ^ 2) (powerSum p6 2) = true := by
      have h1 : p6 ^ 2 = p6 * p6 := sq p6
      have h2 : powerSum p6 2 = 1 + p6 + p6 * p6 := by simp [powerSum, sq]
      rw [h1, h2]; exact hchk
    exact checkE6NotIn35_sound hp6 he6_2 hchk' hn21 hab hdelta_mem

private def checkE5Loop35 (c4 s4 p5 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pw5, sp5 =>
    let m := c4 * pw5
    if Nat.ble 1000000000000000000000 (m * (p5 + 2)) then true
    else
      let sm := s4 * sp5
      if Nat.ble (2 * m) sm then true
      else
        (Nat.beq (sp5 % 3) 0 || Nat.beq (sp5 % 5) 0 || gcdOk35 (Nat.gcd sm (2 * m)) ||
          checkLeafFast35 m sm p5) &&
          checkE5Loop35 c4 s4 p5 fuel (pw5 * p5) (1 + p5 * sp5)

private def checkE5OneCand (c4 s4 cand : ℕ) : Bool :=
  let m := c4 * cand
  let sm := s4 * (cand + 1)
  if Nat.ble (2 * m) sm then true
  else checkLeafFast35 m sm cand

private def checkE5BigMod30Inner (c4 s4 p5lo p5hi : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, base30 =>
    let c1 := base30 + 1
    if Nat.ble (p5hi + 1) c1 || Nat.ble 1000000000000000000000 (c4 * c1 * (c1 + 2)) then true
    else
      let ok1 := Nat.ble (c1 + 1) p5lo || checkE5OneCand c4 s4 c1
      let c7 := base30 + 7
      let ok7 :=
        if Nat.ble (p5hi + 1) c7 || Nat.ble 1000000000000000000000 (c4 * c7 * (c7 + 2)) then true
        else Nat.ble (c7 + 1) p5lo || checkE5OneCand c4 s4 c7
      let c13 := base30 + 13
      let ok13 :=
        if Nat.ble (p5hi + 1) c13 || Nat.ble 1000000000000000000000 (c4 * c13 * (c13 + 2)) then true
        else Nat.ble (c13 + 1) p5lo || checkE5OneCand c4 s4 c13
      ok1 && ok7 && ok13 && checkE5BigMod30Inner c4 s4 p5lo p5hi fuel (base30 + 30)

private def checkE5BigMod30Outer (c4 s4 p5lo p5hi : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, base30 =>
    let c1 := base30 + 1
    if Nat.ble (p5hi + 1) c1 || Nat.ble 1000000000000000000000 (c4 * c1 * (c1 + 2)) then true
    else
      checkE5BigMod30Inner c4 s4 p5lo p5hi 50 base30 &&
        checkE5BigMod30Outer c4 s4 p5lo p5hi fuel (base30 + 1500)

private def checkE5BigSqInner (c4 s4 p5hi : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, cand =>
    if Nat.ble (p5hi + 1) cand || Nat.ble 1000000000000000000000 (c4 * cand * cand * (cand + 2)) then true
    else
      checkE5Loop35 c4 s4 cand 15 (cand * cand) (1 + cand + cand * cand) &&
        checkE5BigSqInner c4 s4 p5hi fuel (cand + 2)

private def checkE5BigSqOuter (c4 s4 p5hi : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, cand =>
    if Nat.ble (p5hi + 1) cand || Nat.ble 1000000000000000000000 (c4 * cand * cand * (cand + 2)) then true
    else
      checkE5BigSqInner c4 s4 p5hi 100 cand &&
        checkE5BigSqOuter c4 s4 p5hi fuel (cand + 200)

private def checkP5Tail35 (c4 s4 p5lo p5hi : ℕ) : Bool :=
  if Nat.ble p5hi 2200 || Nat.ble 1000000000000000000000 (c4 * 2201 * 2203) then true
  else
    let lo := if Nat.ble 2201 p5lo then p5lo else 2201
    let b0 := (lo / 30) * 30
    let odd0 := if Nat.beq (lo % 2) 1 then lo else lo + 1
    checkE5BigMod30Outer c4 s4 lo p5hi 80 b0 && checkE5BigSqOuter c4 s4 p5hi 100 odd0

private def checkP5ListOnlyE1 (c4 s4 p5lo p5hi : ℕ) : List ℕ → Bool
  | [] => checkP5Tail35 c4 s4 p5lo p5hi
  | p5 :: rest =>
    if Nat.ble (p5 + 1) p5lo then checkP5ListOnlyE1 c4 s4 p5lo p5hi rest
    else if Nat.ble (p5hi + 1) p5 then true
    else if Nat.ble 1000000000000000000000 (c4 * p5 * (p5 + 2)) then true
    else checkE5OneCand c4 s4 p5 && checkP5ListOnlyE1 c4 s4 p5lo p5hi rest

private def checkP5ListFull (c4 s4 p5lo p5hi : ℕ) : List ℕ → Bool
  | [] => checkP5Tail35 c4 s4 p5lo p5hi
  | p5 :: rest =>
    if Nat.ble (p5 + 1) p5lo then checkP5ListFull c4 s4 p5lo p5hi rest
    else if Nat.ble (p5hi + 1) p5 then true
    else if Nat.ble 1000000000000000000000 (c4 * p5 * (p5 + 2)) then true
    else
      let ok :=
        if Nat.beq ((p5 + 1) % 3) 0 || Nat.beq ((p5 + 1) % 5) 0 then
          if Nat.ble 1000000000000000000000 (c4 * p5 * p5 * (p5 + 2)) then true
          else checkE5Loop35 c4 s4 p5 15 (p5 * p5) (1 + p5 + p5 * p5)
        else
          checkE5OneCand c4 s4 p5 &&
          (if Nat.ble 1000000000000000000000 (c4 * p5 * p5 * (p5 + 2)) then true
           else checkE5Loop35 c4 s4 p5 15 (p5 * p5) (1 + p5 + p5 * p5))
      ok && checkP5ListFull c4 s4 p5lo p5hi rest

private def checkP5Dispatch35 (c4 s4 p5lo p5hi : ℕ) (p5tail : List ℕ) : Bool :=
  if Nat.ble (p5hi + 1) p5lo || Nat.ble 1000000000000000000000 (c4 * p5lo * (p5lo + 2)) then true
  else if Nat.ble 2201 p5lo then checkP5Tail35 c4 s4 p5lo p5hi
  else if Nat.ble 1000000000000000000000 (c4 * p5lo * p5lo * (p5lo + 2)) then
    checkP5ListOnlyE1 c4 s4 p5lo p5hi primesMod30
  else
    checkP5ListFull c4 s4 p5lo p5hi p5tail

private def checkE4Loop35 (c3 s3 p4 : ℕ) (p5tail : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pw4, sp4 =>
    let c4 := c3 * pw4
    if Nat.ble 1000000000000000000000 (c4 * (p4 + 2) * (p4 + 4)) then true
    else
      let s4 := s3 * sp4
      if Nat.ble (2 * c4) s4 then true
      else
        let d4 := 2 * c4 - s4
        let p5lo := let a := p4 + 1; let b := s4 / d4 + 1; if Nat.ble a b then b else a
        let p5hi := (2 * s4) / d4 + 2
        (Nat.beq (sp4 % 3) 0 || Nat.beq (sp4 % 5) 0 || gcdOk35 (Nat.gcd s4 (2 * c4)) ||
          checkP5Dispatch35 c4 s4 p5lo p5hi p5tail) &&
          checkE4Loop35 c3 s3 p4 p5tail fuel (pw4 * p4) (1 + p4 * sp4)

private def checkP4List35 (c3 s3 p4lo : ℕ) : List ℕ → Bool
  | [] =>
    Nat.ble 1000000000000000000000 (c3 * 2201 * 2203 * 2205) ||
      Nat.ble (s3 * 2201 * 2203 * 2205) (2 * c3 * 2200 * 2202 * 2204)
  | p4 :: rest =>
    if Nat.ble (p4 + 1) p4lo then checkP4List35 c3 s3 p4lo rest
    else if Nat.ble 1000000000000000000000 (c3 * p4 * (p4 + 2) * (p4 + 4)) then true
    else if Nat.ble (s3 * p4 * (p4 + 2) * (p4 + 4)) (2 * c3 * (p4 - 1) * (p4 + 1) * (p4 + 3)) then true
    else checkE4Loop35 c3 s3 p4 rest 25 p4 (1 + p4) && checkP4List35 c3 s3 p4lo rest

private def checkE3Loop35 (c2 s2 p3 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pw3, sp3 =>
    let c3 := c2 * pw3
    if Nat.ble 1000000000000000000000 (c3 * (p3 + 2) * (p3 + 4) * (p3 + 6)) then true
    else
      let s3 := s2 * sp3
      if Nat.ble (2 * c3) s3 then true
      else
        let d3 := 2 * c3 - s3
        let p4lo := let a := p3 + 1; let b := s3 / d3 + 1; if Nat.ble a b then b else a
        (Nat.beq (sp3 % 3) 0 || Nat.beq (sp3 % 5) 0 || gcdOk35 (Nat.gcd s3 (2 * c3)) ||
          checkP4List35 c3 s3 p4lo primes11To2200) &&
          checkE3Loop35 c2 s2 p3 fuel (pw3 * p3) (1 + p3 * sp3)

private def checkE2Loop35 (c1 s1 p3 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pw2, sp2 =>
    let c2 := c1 * pw2
    if Nat.ble 1000000000000000000000 (c2 * p3 * (p3 + 2) * (p3 + 4) * (p3 + 6)) then true
    else
      let s2 := s1 * sp2
      let ok :=
        if gcdOk35 (Nat.gcd s2 (2 * c2)) ||
           Nat.ble (s2 * p3 * (p3 + 2) * (p3 + 4) * (p3 + 6))
             (2 * c2 * (p3 - 1) * (p3 + 1) * (p3 + 3) * (p3 + 5)) then true
        else checkE3Loop35 c2 s2 p3 30 p3 (1 + p3)
      ok && checkE2Loop35 c1 s1 p3 fuel (pw2 * 25) (1 + 5 * (1 + 5 * sp2))

private def checkE1Loop35 (p3 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pw1, sp1 =>
    if Nat.ble 1000000000000000000000 (pw1 * 25 * p3 * (p3 + 2) * (p3 + 4) * (p3 + 6)) then true
    else
      (Nat.beq (sp1 % 5) 0 || checkE2Loop35 pw1 sp1 p3 20 25 31) &&
        checkE1Loop35 p3 fuel (pw1 * 3) (1 + 3 * sp1)

private lemma chk35_11 : checkE1Loop35 11 45 9 13 = true := by decide +kernel
private lemma chk35_13 : checkE1Loop35 13 45 9 13 = true := by decide +kernel
private lemma chk35_17 : checkE1Loop35 17 45 9 13 = true := by decide +kernel
private lemma chk35_19 : checkE1Loop35 19 45 9 13 = true := by decide +kernel
private lemma chk35_23 : checkE1Loop35 23 45 9 13 = true := by decide +kernel
private lemma chk35_29 : checkE1Loop35 29 45 9 13 = true := by decide +kernel
private lemma chk35_31 : checkE1Loop35 31 45 9 13 = true := by decide +kernel
private lemma chk35_37 : checkE1Loop35 37 45 9 13 = true := by decide +kernel
private lemma chk35_41 : checkE1Loop35 41 45 9 13 = true := by decide +kernel
private lemma chk35_43 : checkE1Loop35 43 45 9 13 = true := by decide +kernel
private lemma chk35_47 : checkE1Loop35 47 45 9 13 = true := by decide +kernel
private lemma chk35_53 : checkE1Loop35 53 45 9 13 = true := by decide +kernel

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

private lemma checkE5Loop35_sound {c4 s4 p5 p6 e5 e6 fuel k : ℕ}
    (hp5 : p5.Prime) (hp6 : p6.Prime) (hp56 : p5 + 2 ≤ p6)
    (hke : k ≤ e5) (he6 : 1 ≤ e6)
    (h68_sm : 68 ≤ s4 * powerSum p5 e5)
    (hsm_lt : s4 * powerSum p5 e5 < 2 * (c4 * p5 ^ e5))
    (hn21 : c4 * p5 ^ e5 * p6 ^ e6 < 10 ^ 21)
    (hab : 2 * (c4 * p5 ^ e5 * p6 ^ e6) < s4 * powerSum p5 e5 * powerSum p6 e6)
    (hnd3 : powerSum p5 e5 % 3 ≠ 0) (hnd5 : powerSum p5 e5 % 5 ≠ 0)
    (hchk : checkE5Loop35 c4 s4 p5 fuel (p5 ^ k) (powerSum p5 k) = true) :
    3 ≤ 2 * (c4 * p5 ^ e5) - s4 * powerSum p5 e5 ∧
    s4 * powerSum p5 e5 * powerSum p6 e6 - 2 * (c4 * p5 ^ e5 * p6 ^ e6) ∉ M35 := by
  induction fuel generalizing k with
  | zero => simp [checkE5Loop35] at hchk
  | succ f ih =>
    simp only [checkE5Loop35] at hchk
    have hp6e : p5 + 2 ≤ p6 ^ e6 := le_trans hp56 (le_self_pow₀ hp6.pos (by omega))
    by_cases hbig : Nat.ble 1000000000000000000000 (c4 * p5 ^ k * (p5 + 2)) = true
    · rw [Nat.ble_eq] at hbig
      have : c4 * p5 ^ k * (p5 + 2) ≤ c4 * p5 ^ e5 * p6 ^ e6 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left c4 (Nat.pow_le_pow_right hp5.pos hke)) hp6e
      omega
    · rw [if_neg hbig] at hchk
      by_cases hge : Nat.ble (2 * (c4 * p5 ^ k)) (s4 * powerSum p5 k) = true
      · rw [Nat.ble_eq] at hge
        have hmono := powerSum_ratio_mono (p := p5) hke
        have h1 : 2 * (c4 * p5 ^ k) * p5 ^ e5 ≤ s4 * powerSum p5 k * p5 ^ e5 :=
          Nat.mul_le_mul_right _ hge
        have h2 : s4 * (powerSum p5 k * p5 ^ e5) ≤ s4 * (powerSum p5 e5 * p5 ^ k) :=
          Nat.mul_le_mul_left s4 hmono
        have h3 : s4 * powerSum p5 e5 * p5 ^ k < 2 * (c4 * p5 ^ e5) * p5 ^ k :=
          Nat.mul_lt_mul_of_pos_right hsm_lt (pow_pos hp5.pos k)
        linarith
      · rw [if_neg hge] at hchk
        simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at hchk
        by_cases hkeq : k = e5
        · subst hkeq
          rcases hchk.1 with ((h3 | h5) | hgcd) | hleaf
          · exact absurd h3 hnd3
          · exact absurd h5 hnd5
          · exact gcdOk35_sound (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _) hsm_lt
              (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)
              (by rw [show 2 * (c4 * p5 ^ k * p6 ^ e6) = 2 * (c4 * p5 ^ k) * p6 ^ e6 by ring]
                  exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _) hgcd
          · exact checkLeafFast35_sound hp6 hp56 he6 h68_sm hsm_lt hn21 hab hleaf
        · have hnext : checkE5Loop35 c4 s4 p5 f (p5 ^ (k + 1)) (powerSum p5 (k + 1)) = true := by
            rw [← (pow_succ p5 k).symm, ← (powerSum_succ_eq p5 k).symm]; exact hchk.2
          exact ih (by omega) hnext

private lemma checkE5OneCand_sound {c4 s4 p5 p6 e6 : ℕ}
    (hp6 : p6.Prime) (hp56 : p5 + 2 ≤ p6) (he6 : 1 ≤ e6)
    (h68_sm : 68 ≤ s4 * (p5 + 1))
    (hsm_lt : s4 * (p5 + 1) < 2 * (c4 * p5))
    (hn21 : c4 * p5 * p6 ^ e6 < 10 ^ 21)
    (hab : 2 * (c4 * p5 * p6 ^ e6) < s4 * (p5 + 1) * powerSum p6 e6)
    (hchk : checkE5OneCand c4 s4 p5 = true) :
    3 ≤ 2 * (c4 * p5) - s4 * (p5 + 1) ∧
    s4 * (p5 + 1) * powerSum p6 e6 - 2 * (c4 * p5 * p6 ^ e6) ∉ M35 := by
  simp only [checkE5OneCand] at hchk
  have hnot : ¬ Nat.ble (2 * (c4 * p5)) (s4 * (p5 + 1)) = true := by rw [Nat.ble_eq]; omega
  rw [if_neg hnot] at hchk
  exact checkLeafFast35_sound hp6 hp56 he6 h68_sm hsm_lt hn21 hab hchk

private lemma checkE5BigMod30Inner_sound {c4 s4 p5lo p5hi p5 p6 e6 fuel base30 : ℕ}
    (hp6 : p6.Prime) (hp56 : p5 + 2 ≤ p6) (he6 : 1 ≤ e6)
    (hp5_lo : p5lo ≤ p5) (hp5_hi : p5 ≤ p5hi)
    (hp5_mod : p5 % 30 = 1 ∨ p5 % 30 = 7 ∨ p5 % 30 = 13)
    (hb_div : base30 % 30 = 0) (hb_le : base30 ≤ p5) (hb_lt : p5 < base30 + 30 * fuel)
    (h68_sm : 68 ≤ s4 * (p5 + 1))
    (hsm_lt : s4 * (p5 + 1) < 2 * (c4 * p5))
    (hn21 : c4 * p5 * p6 ^ e6 < 10 ^ 21)
    (hab : 2 * (c4 * p5 * p6 ^ e6) < s4 * (p5 + 1) * powerSum p6 e6)
    (hchk : checkE5BigMod30Inner c4 s4 p5lo p5hi fuel base30 = true) :
    3 ≤ 2 * (c4 * p5) - s4 * (p5 + 1) ∧
    s4 * (p5 + 1) * powerSum p6 e6 - 2 * (c4 * p5 * p6 ^ e6) ∉ M35 := by
  induction fuel generalizing base30 with
  | zero => omega
  | succ f ih =>
    simp only [checkE5BigMod30Inner] at hchk
    have hp6e : p5 + 2 ≤ p6 ^ e6 := le_trans hp56 (le_self_pow₀ hp6.pos (by omega))
    have hc4p5_lt : c4 * p5 * (p5 + 2) < 1000000000000000000000 := by
      have : c4 * p5 * (p5 + 2) ≤ c4 * p5 * p6 ^ e6 := Nat.mul_le_mul_left _ hp6e
      omega
    have hmono_lim : ∀ c, c ≤ p5 → ¬ (Nat.ble (p5hi + 1) c ||
        Nat.ble 1000000000000000000000 (c4 * c * (c + 2))) = true := by
      intro c hcp5
      rw [Bool.or_eq_true, Nat.ble_eq, Nat.ble_eq]
      rintro (h1 | h2)
      · omega
      · have hle : c4 * c * (c + 2) ≤ c4 * p5 * (p5 + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left c4 hcp5) (by omega)
        omega
    have hnot1 : ¬ (Nat.ble (p5hi + 1) (base30 + 1) ||
        Nat.ble 1000000000000000000000 (c4 * (base30 + 1) * (base30 + 1 + 2))) = true :=
      hmono_lim (base30 + 1) (by omega)
    rw [if_neg hnot1] at hchk
    simp only [Bool.and_eq_true] at hchk
    by_cases hlt30 : p5 < base30 + 30
    · rcases hp5_mod with hm1 | hm7 | hm13
      · have heq : p5 = base30 + 1 := by omega
        subst heq
        have hok1 := hchk.1.1.1
        rw [Bool.or_eq_true, Nat.ble_eq] at hok1
        rcases hok1 with hlt | hcand
        · omega
        · exact checkE5OneCand_sound hp6 hp56 he6 h68_sm hsm_lt hn21 hab hcand
      · have heq : p5 = base30 + 7 := by omega
        subst heq
        have hok7 := hchk.1.1.2
        rw [if_neg (hmono_lim (base30 + 7) le_rfl), Bool.or_eq_true, Nat.ble_eq] at hok7
        rcases hok7 with hlt | hcand
        · omega
        · exact checkE5OneCand_sound hp6 hp56 he6 h68_sm hsm_lt hn21 hab hcand
      · have heq : p5 = base30 + 13 := by omega
        subst heq
        have hok13 := hchk.1.2
        rw [if_neg (hmono_lim (base30 + 13) le_rfl), Bool.or_eq_true, Nat.ble_eq] at hok13
        rcases hok13 with hlt | hcand
        · omega
        · exact checkE5OneCand_sound hp6 hp56 he6 h68_sm hsm_lt hn21 hab hcand
    · exact ih (by omega) (by omega) (by omega) hchk.2

private lemma checkE5BigMod30Outer_sound {c4 s4 p5lo p5hi p5 p6 e6 fuel base30 : ℕ}
    (hp6 : p6.Prime) (hp56 : p5 + 2 ≤ p6) (he6 : 1 ≤ e6)
    (hp5_lo : p5lo ≤ p5) (hp5_hi : p5 ≤ p5hi)
    (hp5_mod : p5 % 30 = 1 ∨ p5 % 30 = 7 ∨ p5 % 30 = 13)
    (hb_div : base30 % 30 = 0) (hb_le : base30 ≤ p5)
    (h68_sm : 68 ≤ s4 * (p5 + 1))
    (hsm_lt : s4 * (p5 + 1) < 2 * (c4 * p5))
    (hn21 : c4 * p5 * p6 ^ e6 < 10 ^ 21)
    (hab : 2 * (c4 * p5 * p6 ^ e6) < s4 * (p5 + 1) * powerSum p6 e6)
    (hchk : checkE5BigMod30Outer c4 s4 p5lo p5hi fuel base30 = true) :
    3 ≤ 2 * (c4 * p5) - s4 * (p5 + 1) ∧
    s4 * (p5 + 1) * powerSum p6 e6 - 2 * (c4 * p5 * p6 ^ e6) ∉ M35 := by
  induction fuel generalizing base30 with
  | zero => simp [checkE5BigMod30Outer] at hchk
  | succ f ih =>
    simp only [checkE5BigMod30Outer] at hchk
    have hp6e : p5 + 2 ≤ p6 ^ e6 := le_trans hp56 (le_self_pow₀ hp6.pos (by omega))
    have hc4p5_lt : c4 * p5 * (p5 + 2) < 1000000000000000000000 := by
      have : c4 * p5 * (p5 + 2) ≤ c4 * p5 * p6 ^ e6 := Nat.mul_le_mul_left _ hp6e
      omega
    have hnot1 : ¬ (Nat.ble (p5hi + 1) (base30 + 1) ||
        Nat.ble 1000000000000000000000 (c4 * (base30 + 1) * (base30 + 1 + 2))) = true := by
      rw [Bool.or_eq_true, Nat.ble_eq, Nat.ble_eq]
      rintro (h1 | h2)
      · omega
      · have hle : c4 * (base30 + 1) * (base30 + 1 + 2) ≤ c4 * p5 * (p5 + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left c4 (by omega)) (by omega)
        omega
    rw [if_neg hnot1, Bool.and_eq_true] at hchk
    by_cases hlt : p5 < base30 + 1500
    · exact checkE5BigMod30Inner_sound hp6 hp56 he6 hp5_lo hp5_hi hp5_mod hb_div hb_le
        (by omega) h68_sm hsm_lt hn21 hab hchk.1
    · exact ih (by omega) (by omega) hchk.2

private lemma checkE5BigSqInner_sound {c4 s4 p5hi p5 p6 e5 e6 fuel cand : ℕ}
    (hp5 : p5.Prime) (hp6 : p6.Prime) (hp56 : p5 + 2 ≤ p6)
    (he5 : 2 ≤ e5) (he6 : 1 ≤ e6)
    (hp5_hi : p5 ≤ p5hi) (hodd_c : cand % 2 = 1) (hodd_p : p5 % 2 = 1)
    (hc_le : cand ≤ p5) (hc_lt : p5 < cand + 2 * fuel)
    (h68_sm : 68 ≤ s4 * powerSum p5 e5)
    (hsm_lt : s4 * powerSum p5 e5 < 2 * (c4 * p5 ^ e5))
    (hn21 : c4 * p5 ^ e5 * p6 ^ e6 < 10 ^ 21)
    (hab : 2 * (c4 * p5 ^ e5 * p6 ^ e6) < s4 * powerSum p5 e5 * powerSum p6 e6)
    (hnd3 : powerSum p5 e5 % 3 ≠ 0) (hnd5 : powerSum p5 e5 % 5 ≠ 0)
    (hchk : checkE5BigSqInner c4 s4 p5hi fuel cand = true) :
    3 ≤ 2 * (c4 * p5 ^ e5) - s4 * powerSum p5 e5 ∧
    s4 * powerSum p5 e5 * powerSum p6 e6 - 2 * (c4 * p5 ^ e5 * p6 ^ e6) ∉ M35 := by
  induction fuel generalizing cand with
  | zero => omega
  | succ f ih =>
    simp only [checkE5BigSqInner] at hchk
    have hp6e : p5 + 2 ≤ p6 ^ e6 := le_trans hp56 (le_self_pow₀ hp6.pos (by omega))
    have hnot : ¬ (Nat.ble (p5hi + 1) cand ||
        Nat.ble 1000000000000000000000 (c4 * cand * cand * (cand + 2))) = true := by
      rw [Bool.or_eq_true, Nat.ble_eq, Nat.ble_eq]
      rintro (h1 | h2)
      · omega
      · have hsq : cand * cand ≤ p5 ^ e5 := by
          calc cand * cand ≤ p5 * p5 := Nat.mul_le_mul hc_le hc_le
            _ = p5 ^ 2 := (sq p5).symm
            _ ≤ p5 ^ e5 := Nat.pow_le_pow_right hp5.pos he5
        have hle : c4 * cand * cand * (cand + 2) ≤ c4 * p5 ^ e5 * p6 ^ e6 := by
          rw [mul_assoc c4 cand cand]
          exact Nat.mul_le_mul (Nat.mul_le_mul_left c4 hsq) (by omega)
        omega
    rw [if_neg hnot, Bool.and_eq_true] at hchk
    by_cases heq : cand = p5
    · subst heq
      have hchk' : checkE5Loop35 c4 s4 cand 15 (cand ^ 2) (powerSum cand 2) = true := by
        rw [sq, show powerSum cand 2 = 1 + cand + cand * cand by simp [powerSum, sq]]; exact hchk.1
      exact checkE5Loop35_sound hp5 hp6 hp56 he5 he6 h68_sm hsm_lt hn21 hab hnd3 hnd5 hchk'
    · exact ih (by omega) (by omega) (by omega) hchk.2

private lemma checkE5BigSqOuter_sound {c4 s4 p5hi p5 p6 e5 e6 fuel cand : ℕ}
    (hp5 : p5.Prime) (hp6 : p6.Prime) (hp56 : p5 + 2 ≤ p6)
    (he5 : 2 ≤ e5) (he6 : 1 ≤ e6)
    (hp5_hi : p5 ≤ p5hi) (hodd_c : cand % 2 = 1) (hodd_p : p5 % 2 = 1)
    (hc_le : cand ≤ p5)
    (h68_sm : 68 ≤ s4 * powerSum p5 e5)
    (hsm_lt : s4 * powerSum p5 e5 < 2 * (c4 * p5 ^ e5))
    (hn21 : c4 * p5 ^ e5 * p6 ^ e6 < 10 ^ 21)
    (hab : 2 * (c4 * p5 ^ e5 * p6 ^ e6) < s4 * powerSum p5 e5 * powerSum p6 e6)
    (hnd3 : powerSum p5 e5 % 3 ≠ 0) (hnd5 : powerSum p5 e5 % 5 ≠ 0)
    (hchk : checkE5BigSqOuter c4 s4 p5hi fuel cand = true) :
    3 ≤ 2 * (c4 * p5 ^ e5) - s4 * powerSum p5 e5 ∧
    s4 * powerSum p5 e5 * powerSum p6 e6 - 2 * (c4 * p5 ^ e5 * p6 ^ e6) ∉ M35 := by
  induction fuel generalizing cand with
  | zero => simp [checkE5BigSqOuter] at hchk
  | succ f ih =>
    simp only [checkE5BigSqOuter] at hchk
    have hp6e : p5 + 2 ≤ p6 ^ e6 := le_trans hp56 (le_self_pow₀ hp6.pos (by omega))
    have hnot : ¬ (Nat.ble (p5hi + 1) cand ||
        Nat.ble 1000000000000000000000 (c4 * cand * cand * (cand + 2))) = true := by
      rw [Bool.or_eq_true, Nat.ble_eq, Nat.ble_eq]
      rintro (h1 | h2)
      · omega
      · have hsq : cand * cand ≤ p5 ^ e5 := by
          calc cand * cand ≤ p5 * p5 := Nat.mul_le_mul hc_le hc_le
            _ = p5 ^ 2 := (sq p5).symm
            _ ≤ p5 ^ e5 := Nat.pow_le_pow_right hp5.pos he5
        have hle : c4 * cand * cand * (cand + 2) ≤ c4 * p5 ^ e5 * p6 ^ e6 := by
          rw [mul_assoc c4 cand cand]
          exact Nat.mul_le_mul (Nat.mul_le_mul_left c4 hsq) (by omega)
        omega
    rw [if_neg hnot, Bool.and_eq_true] at hchk
    by_cases hlt : p5 < cand + 200
    · exact checkE5BigSqInner_sound hp5 hp6 hp56 he5 he6 hp5_hi hodd_c hodd_p hc_le
        (by omega) h68_sm hsm_lt hn21 hab hnd3 hnd5 hchk.1
    · exact ih (by omega) (by omega) hchk.2

private lemma checkP5Tail35_sound {c4 s4 p5lo p5hi p5 p6 e5 e6 : ℕ}
    (hp5 : p5.Prime) (hp6 : p6.Prime) (hp5_2201 : 2201 ≤ p5) (hp56 : p5 + 2 ≤ p6)
    (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hp5_lo : p5lo ≤ p5) (hp5_hi : p5 ≤ p5hi)
    (h68_sm : 68 ≤ s4 * powerSum p5 e5)
    (hsm_lt : s4 * powerSum p5 e5 < 2 * (c4 * p5 ^ e5))
    (hn21 : c4 * p5 ^ e5 * p6 ^ e6 < 10 ^ 21)
    (hab : 2 * (c4 * p5 ^ e5 * p6 ^ e6) < s4 * powerSum p5 e5 * powerSum p6 e6)
    (hnd3 : powerSum p5 e5 % 3 ≠ 0) (hnd5 : powerSum p5 e5 % 5 ≠ 0)
    (hchk : checkP5Tail35 c4 s4 p5lo p5hi = true) :
    3 ≤ 2 * (c4 * p5 ^ e5) - s4 * powerSum p5 e5 ∧
    s4 * powerSum p5 e5 * powerSum p6 e6 - 2 * (c4 * p5 ^ e5 * p6 ^ e6) ∉ M35 := by
  simp only [checkP5Tail35] at hchk
  have hp6e : p5 + 2 ≤ p6 ^ e6 := le_trans hp56 (le_self_pow₀ hp6.pos (by omega))
  have hnot : ¬ (Nat.ble p5hi 2200 || Nat.ble 1000000000000000000000 (c4 * 2201 * 2203)) = true := by
    rw [Bool.or_eq_true, Nat.ble_eq, Nat.ble_eq]
    rintro (h1 | h2)
    · omega
    · have hle : c4 * 2201 * 2203 ≤ c4 * p5 ^ e5 * p6 ^ e6 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left c4 (le_trans hp5_2201 (le_self_pow₀ hp5.pos (by omega))))
          (by omega)
      omega
  rw [if_neg hnot, Bool.and_eq_true] at hchk
  set lo := if Nat.ble 2201 p5lo then p5lo else 2201
  have hlo_le : lo ≤ p5 := by
    dsimp only [lo]; split_ifs <;> omega
  have hp5_odd : p5 % 2 = 1 := hp5.eq_two_or_odd.resolve_left (by omega)
  by_cases he5_1 : e5 = 1
  · subst he5_1
    have hps1 : powerSum p5 1 = p5 + 1 := by simp [powerSum]; omega
    simp only [pow_one, hps1] at h68_sm hsm_lt hn21 hab hnd3 hnd5 ⊢
    have hp5_mod : p5 % 30 = 1 ∨ p5 % 30 = 7 ∨ p5 % 30 = 13 := by
      have hne3 : p5 % 3 ≠ 0 := fun h0 => by
        have := (Nat.prime_dvd_prime_iff_eq (by decide) hp5).mp (Nat.dvd_of_mod_eq_zero h0); omega
      have hne5 : p5 % 5 ≠ 0 := fun h0 => by
        have := (Nat.prime_dvd_prime_iff_eq (by decide) hp5).mp (Nat.dvd_of_mod_eq_zero h0); omega
      have h30 : p5 % 30 < 30 := Nat.mod_lt p5 (by decide)
      have hr2 : (p5 % 30) % 2 = 1 := by omega
      have hr3 : (p5 % 30) % 3 ≠ 0 := by omega
      have hr5 : (p5 % 30) % 5 ≠ 0 := by omega
      have hr3p : (p5 % 30 + 1) % 3 ≠ 0 := by omega
      have hr5p : (p5 % 30 + 1) % 5 ≠ 0 := by omega
      generalize p5 % 30 = r at h30 hr2 hr3 hr5 hr3p hr5p ⊢
      interval_cases r <;> simp_all
    have hb_div : (lo / 30 * 30) % 30 = 0 := Nat.mul_mod_left _ 30
    have hb_le : lo / 30 * 30 ≤ p5 := le_trans (Nat.div_mul_le_self lo 30) hlo_le
    exact checkE5BigMod30Outer_sound hp6 hp56 he6 hlo_le hp5_hi hp5_mod hb_div hb_le
      h68_sm hsm_lt hn21 hab hchk.1
  · have hodd_c : (if Nat.beq (lo % 2) 1 then lo else lo + 1) % 2 = 1 := by
      split_ifs with h
      · rw [Nat.beq_eq] at h; exact h
      · rw [Nat.beq_eq] at h; omega
    have hc_le : (if Nat.beq (lo % 2) 1 then lo else lo + 1) ≤ p5 := by
      split_ifs with h
      · exact hlo_le
      · rw [Nat.beq_eq] at h; omega
    exact checkE5BigSqOuter_sound hp5 hp6 hp56 (by omega) he6 hp5_hi hodd_c hp5_odd hc_le
      h68_sm hsm_lt hn21 hab hnd3 hnd5 hchk.2

private lemma checkP5Dispatch35_sound {c4 s4 p5lo p5hi p5 p6 e5 e6 : ℕ} {p5tail : List ℕ}
    (hp5 : p5.Prime) (hp6 : p6.Prime) (hp5_11 : 11 ≤ p5) (hp56 : p5 + 2 ≤ p6)
    (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hp5_lo : p5lo ≤ p5) (hp5_hi : p5 ≤ p5hi)
    (hp5_tail : p5 ≤ 2201 → p5 ∈ p5tail)
    (hp5_tail_pw : p5tail.Pairwise (· < ·))
    (hp5_tail_le22 : ∀ x ∈ p5tail, x ≤ 2201)
    (h68_sm : 68 ≤ s4 * powerSum p5 e5)
    (hsm_lt : s4 * powerSum p5 e5 < 2 * (c4 * p5 ^ e5))
    (hn21 : c4 * p5 ^ e5 * p6 ^ e6 < 10 ^ 21)
    (hab : 2 * (c4 * p5 ^ e5 * p6 ^ e6) < s4 * powerSum p5 e5 * powerSum p6 e6)
    (hnd3 : powerSum p5 e5 % 3 ≠ 0) (hnd5 : powerSum p5 e5 % 5 ≠ 0)
    (hchk : checkP5Dispatch35 c4 s4 p5lo p5hi p5tail = true) :
    3 ≤ 2 * (c4 * p5 ^ e5) - s4 * powerSum p5 e5 ∧
    s4 * powerSum p5 e5 * powerSum p6 e6 - 2 * (c4 * p5 ^ e5 * p6 ^ e6) ∉ M35 := by
  simp only [checkP5Dispatch35] at hchk
  have hp6e : p5 + 2 ≤ p6 ^ e6 := le_trans hp56 (le_self_pow₀ hp6.pos (by omega))
  have hp5e : p5 ≤ p5 ^ e5 := le_self_pow₀ hp5.pos (by omega)
  have hnot1 : ¬ (Nat.ble (p5hi + 1) p5lo || Nat.ble 1000000000000000000000 (c4 * p5lo * (p5lo + 2))) = true := by
    rw [Bool.or_eq_true, Nat.ble_eq, Nat.ble_eq]
    rintro (h1 | h2)
    · omega
    · have : c4 * p5lo * (p5lo + 2) ≤ c4 * p5 ^ e5 * p6 ^ e6 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left c4 (le_trans hp5_lo hp5e)) (by omega)
      omega
  rw [if_neg hnot1] at hchk
  by_cases hlo_big : Nat.ble 2201 p5lo = true
  · rw [if_pos hlo_big] at hchk
    rw [Nat.ble_eq] at hlo_big
    exact checkP5Tail35_sound hp5 hp6 (by omega) hp56 he5 he6 hp5_lo hp5_hi h68_sm hsm_lt hn21 hab hnd3 hnd5 hchk
  · rw [if_neg hlo_big] at hchk
    by_cases honly1 : Nat.ble 1000000000000000000000 (c4 * p5lo * p5lo * (p5lo + 2)) = true
    · rw [if_pos honly1] at hchk
      rw [Nat.ble_eq] at honly1
      have he5_1 : e5 = 1 := by
        by_contra hne
        have he5_2 : 2 ≤ e5 := by omega
        have hsq : p5lo * p5lo ≤ p5 ^ e5 := by
          calc p5lo * p5lo ≤ p5 * p5 := Nat.mul_le_mul hp5_lo hp5_lo
            _ = p5 ^ 2 := (sq p5).symm
            _ ≤ p5 ^ e5 := Nat.pow_le_pow_right hp5.pos he5_2
        have : c4 * p5lo * p5lo * (p5lo + 2) ≤ c4 * p5 ^ e5 * p6 ^ e6 := by
          rw [mul_assoc c4 p5lo p5lo]
          exact Nat.mul_le_mul (Nat.mul_le_mul_left c4 hsq) (by omega)
        omega
      subst he5_1
      have hps1 : powerSum p5 1 = p5 + 1 := by simp [powerSum]; omega
      simp only [pow_one, hps1] at h68_sm hsm_lt hn21 hab hnd3 hnd5 ⊢
      have hmem30 : p5 ≤ 2201 → p5 ∈ primesMod30 := fun h22 =>
        mem_primesMod30 hp5 hp5_11 h22 (by omega) (by omega)
      have haux_e1' : ∀ (ps : List ℕ), ps.Pairwise (· < ·) → (∀ x ∈ ps, x ≤ 2201) →
          (p5 ≤ 2201 → p5 ∈ ps) →
          checkP5ListOnlyE1 c4 s4 p5lo p5hi ps = true →
          3 ≤ 2 * (c4 * p5) - s4 * (p5 + 1) ∧
          s4 * (p5 + 1) * powerSum p6 e6 - 2 * (c4 * p5 * p6 ^ e6) ∉ M35 := by
        intro ps
        induction ps with
        | nil =>
          intro _ _ hmem h
          simp only [checkP5ListOnlyE1] at h
          have hp5_2201 : 2201 ≤ p5 := by by_contra! hlt; exact absurd (hmem (by omega)) (by simp)
          simpa [pow_one, hps1] using checkP5Tail35_sound hp5 hp6 hp5_2201 hp56 le_rfl he6 hp5_lo hp5_hi
            (by rw [hps1]; exact h68_sm) (by rw [pow_one, hps1]; exact hsm_lt)
            (by rw [pow_one]; exact hn21) (by rw [pow_one, hps1]; exact hab)
            (by rw [hps1]; exact hnd3) (by rw [hps1]; exact hnd5) h
        | cons q rest ih =>
          intro hpw hle22 hmem h
          simp only [checkP5ListOnlyE1] at h
          have hpw' := List.pairwise_cons.mp hpw
          have hq22 : q ≤ 2201 := hle22 q (by simp)
          have hrest22 : ∀ x ∈ rest, x ≤ 2201 := fun x hx => hle22 x (by simp [hx])
          by_cases hqlo : Nat.ble (q + 1) p5lo = true
          · rw [if_pos hqlo] at h; rw [Nat.ble_eq] at hqlo
            exact ih hpw'.2 hrest22 (fun h22 => (List.mem_cons.mp (hmem h22)).resolve_left (by omega)) h
          · rw [if_neg hqlo] at h
            have hq_le_p5 : q ≤ p5 := by
              by_contra! hgt
              have h22 : p5 ≤ 2201 := by omega
              rcases List.mem_cons.mp (hmem h22) with rfl | hrest
              · omega
              · have := hpw'.1 p5 hrest; omega
            have hnot_hi : ¬ Nat.ble (p5hi + 1) q = true := by rw [Nat.ble_eq]; omega
            have hnot_lim : ¬ Nat.ble 1000000000000000000000 (c4 * q * (q + 2)) = true := by
              rw [Nat.ble_eq]
              have : c4 * q * (q + 2) ≤ c4 * p5 * p6 ^ e6 :=
                Nat.mul_le_mul (Nat.mul_le_mul_left c4 hq_le_p5) (by omega)
              omega
            rw [if_neg hnot_hi, if_neg hnot_lim, Bool.and_eq_true] at h
            by_cases hqp : q = p5
            · subst hqp
              exact checkE5OneCand_sound hp6 hp56 he6 h68_sm hsm_lt hn21 hab h.1
            · exact ih hpw'.2 hrest22 (fun h22 => (List.mem_cons.mp (hmem h22)).resolve_left (by omega)) h.2
      have hmod30_le22 : ∀ x ∈ primesMod30, x ≤ 2201 := by
        have h : primesMod30.all (fun x => decide (x ≤ 2201)) = true := by decide +kernel
        simp only [List.all_eq_true, decide_eq_true_eq] at h; exact h
      exact haux_e1' primesMod30 (strictlySorted_pairwise primesMod30_sorted_chk) hmod30_le22 hmem30 hchk
    · rw [if_neg honly1] at hchk
      have haux_full : ∀ (ps : List ℕ), ps.Pairwise (· < ·) → (∀ x ∈ ps, x ≤ 2201) →
          (p5 ≤ 2201 → p5 ∈ ps) →
          checkP5ListFull c4 s4 p5lo p5hi ps = true →
          3 ≤ 2 * (c4 * p5 ^ e5) - s4 * powerSum p5 e5 ∧
          s4 * powerSum p5 e5 * powerSum p6 e6 - 2 * (c4 * p5 ^ e5 * p6 ^ e6) ∉ M35 := by
        intro ps
        induction ps with
        | nil =>
          intro _ _ hmem h
          simp only [checkP5ListFull] at h
          have hp5_2201 : 2201 ≤ p5 := by by_contra! hlt; exact absurd (hmem (by omega)) (by simp)
          exact checkP5Tail35_sound hp5 hp6 hp5_2201 hp56 he5 he6 hp5_lo hp5_hi h68_sm hsm_lt hn21 hab hnd3 hnd5 h
        | cons q rest ih =>
          intro hpw hle22 hmem h
          simp only [checkP5ListFull] at h
          have hpw' := List.pairwise_cons.mp hpw
          have hq22 : q ≤ 2201 := hle22 q (by simp)
          have hrest22 : ∀ x ∈ rest, x ≤ 2201 := fun x hx => hle22 x (by simp [hx])
          by_cases hqlo : Nat.ble (q + 1) p5lo = true
          · rw [if_pos hqlo] at h; rw [Nat.ble_eq] at hqlo
            exact ih hpw'.2 hrest22 (fun h22 => (List.mem_cons.mp (hmem h22)).resolve_left (by omega)) h
          · rw [if_neg hqlo] at h
            have hq_le_p5 : q ≤ p5 := by
              by_contra! hgt
              have h22 : p5 ≤ 2201 := by omega
              rcases List.mem_cons.mp (hmem h22) with rfl | hrest
              · omega
              · have := hpw'.1 p5 hrest; omega
            have hnot_hi : ¬ Nat.ble (p5hi + 1) q = true := by rw [Nat.ble_eq]; omega
            have hnot_lim : ¬ Nat.ble 1000000000000000000000 (c4 * q * (q + 2)) = true := by
              rw [Nat.ble_eq]
              have : c4 * q * (q + 2) ≤ c4 * p5 ^ e5 * p6 ^ e6 :=
                Nat.mul_le_mul (Nat.mul_le_mul_left c4 (le_trans hq_le_p5 hp5e)) (by omega)
              omega
            rw [if_neg hnot_hi, if_neg hnot_lim, Bool.and_eq_true] at h
            by_cases hqp : q = p5
            · subst hqp
              have hok := h.1
              by_cases he5_1 : e5 = 1
              · subst he5_1
                have hps1 : powerSum q 1 = q + 1 := by simp [powerSum]; omega
                simp only [pow_one, hps1] at h68_sm hsm_lt hn21 hab hnd3 hnd5 ⊢
                have hnot35 : ¬ (Nat.beq ((q + 1) % 3) 0 || Nat.beq ((q + 1) % 5) 0) = true := by
                  rw [Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq]; tauto
                rw [if_neg hnot35, Bool.and_eq_true] at hok
                exact checkE5OneCand_sound hp6 hp56 he6 h68_sm hsm_lt hn21 hab hok.1
              · have he5_2 : 2 ≤ e5 := by omega
                have hnot_sq : ¬ Nat.ble 1000000000000000000000 (c4 * q * q * (q + 2)) = true := by
                  rw [Nat.ble_eq]
                  have hsq : q * q ≤ q ^ e5 := by
                    rw [← sq]; exact Nat.pow_le_pow_right hp5.pos he5_2
                  have : c4 * q * q * (q + 2) ≤ c4 * q ^ e5 * p6 ^ e6 := by
                    rw [mul_assoc c4 q q]; exact Nat.mul_le_mul (Nat.mul_le_mul_left c4 hsq) hp6e
                  omega
                have hloop : checkE5Loop35 c4 s4 q 15 (q ^ 2) (powerSum q 2) = true := by
                  have hrew : q ^ 2 = q * q ∧ powerSum q 2 = 1 + q + q * q :=
                    ⟨sq q, by simp [powerSum, sq]⟩
                  rw [hrew.1, hrew.2]
                  by_cases h35 : (Nat.beq ((q + 1) % 3) 0 || Nat.beq ((q + 1) % 5) 0) = true
                  · rw [if_pos h35, if_neg hnot_sq] at hok; exact hok
                  · rw [if_neg h35, Bool.and_eq_true, if_neg hnot_sq] at hok; exact hok.2
                exact checkE5Loop35_sound hp5 hp6 hp56 he5_2 he6 h68_sm hsm_lt hn21 hab hnd3 hnd5 hloop
            · exact ih hpw'.2 hrest22 (fun h22 => (List.mem_cons.mp (hmem h22)).resolve_left (by omega)) h.2
      exact haux_full p5tail hp5_tail_pw hp5_tail_le22 hp5_tail hchk

private lemma p5_le_p5hi {c4 s4 p5 : ℕ}
    (hp5_2 : 2 ≤ p5) (hs4_lt : s4 < 2 * c4)
    (hdef5 : s4 * (p5 + 1) < 2 * (c4 * p5))
    (hceil : 2 * c4 * (p5 - 1) * (p5 + 1) < s4 * p5 * (p5 + 2)) :
    p5 ≤ (2 * s4) / (2 * c4 - s4) + 2 := by
  set d4 := 2 * c4 - s4
  have hd4_pos : 0 < d4 := by omega
  have h2c4 : 2 * c4 = s4 + d4 := by omega
  have hp5_sub : (p5 - 1) + 1 = p5 := by omega
  have hs4_lt_d4p5 : s4 < d4 * p5 := by nlinarith only [hdef5, h2c4]
  have hp5_sq : (p5 - 1) * (p5 + 1) + 1 = p5 * p5 := by nlinarith only [hp5_sub]
  have hbound : d4 * (p5 * p5) < 2 * s4 * p5 + s4 + d4 := by
    have ha1 : 2 * c4 * (p5 - 1) * (p5 + 1) + (s4 + d4) = (s4 + d4) * (p5 * p5) := by
      calc 2 * c4 * (p5 - 1) * (p5 + 1) + (s4 + d4)
          = (s4 + d4) * ((p5 - 1) * (p5 + 1) + 1) := by rw [h2c4]; ring
        _ = (s4 + d4) * (p5 * p5) := by rw [hp5_sq]
    have ha2 : s4 * p5 * (p5 + 2) = s4 * (p5 * p5) + 2 * s4 * p5 := by ring
    have ha3 : (s4 + d4) * (p5 * p5) = s4 * (p5 * p5) + d4 * (p5 * p5) := by ring
    omega
  by_contra! hgt
  have hdm := Nat.div_add_mod (2 * s4) d4
  have hmlt := Nat.mod_lt (2 * s4) hd4_pos
  have hd4_p5_gt : 2 * s4 + 2 * d4 < d4 * p5 := by
    have hq1 : 2 * s4 < d4 * ((2 * s4) / d4 + 1) := by nlinarith only [hdm, hmlt]
    have hq2 : (2 * s4) / d4 + 3 ≤ p5 := by omega
    have hq3 : d4 * ((2 * s4) / d4 + 3) ≤ d4 * p5 := Nat.mul_le_mul_left d4 hq2
    nlinarith only [hq1, hq3]
  have h1 : (2 * s4 + 2 * d4) * p5 < d4 * (p5 * p5) := by
    have := Nat.mul_lt_mul_of_pos_right hd4_p5_gt (by omega : 0 < p5)
    nlinarith only [this]
  have h2 : s4 + d4 < 2 * d4 * p5 := by nlinarith only [hs4_lt_d4p5, hp5_2]
  nlinarith only [hbound, h1, h2]

private lemma checkE4Loop35_sound {c3 s3 p4 p5 p6 e4 e5 e6 fuel : ℕ} {p5tail : List ℕ}
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp4_11 : 11 ≤ p4) (h45 : p4 < p5) (hp56 : p5 + 2 ≤ p6)
    (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hp5_tail : p5 ≤ 2201 → p5 ∈ p5tail)
    (hp5_tail_pw : p5tail.Pairwise (· < ·))
    (hp5_tail_le22 : ∀ x ∈ p5tail, x ≤ 2201)
    (h68_sm : 68 ≤ s3 * powerSum p4 e4 * powerSum p5 e5)
    (hc4_def : s3 * powerSum p4 e4 < 2 * (c3 * p4 ^ e4))
    (hc4p5_def : s3 * powerSum p4 e4 * (p5 + 1) < 2 * (c3 * p4 ^ e4 * p5))
    (hsm_lt : s3 * powerSum p4 e4 * powerSum p5 e5 < 2 * (c3 * p4 ^ e4 * p5 ^ e5))
    (hn21 : c3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 < 10 ^ 21)
    (hab : 2 * (c3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) < s3 * powerSum p4 e4 * powerSum p5 e5 * powerSum p6 e6)
    (hceil5 : 2 * (c3 * p4 ^ e4) * (p5 - 1) * (p5 + 1) < (s3 * powerSum p4 e4) * p5 * (p5 + 2))
    (hnd3_4 : powerSum p4 e4 % 3 ≠ 0) (hnd5_4 : powerSum p4 e4 % 5 ≠ 0)
    (hnd3_5 : powerSum p5 e5 % 3 ≠ 0) (hnd5_5 : powerSum p5 e5 % 5 ≠ 0)
    (hchk : checkE4Loop35 c3 s3 p4 p5tail fuel (p4 ^ 1) (powerSum p4 1) = true) :
    3 ≤ 2 * (c3 * p4 ^ e4 * p5 ^ e5) - s3 * powerSum p4 e4 * powerSum p5 e5 ∧
    s3 * powerSum p4 e4 * powerSum p5 e5 * powerSum p6 e6 -
      2 * (c3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) ∉ M35 := by
  have hp5_step : p4 + 2 ≤ p5 := odd_prime_step hp4 hp5 (by omega) h45
  have hp6_step : p4 + 4 ≤ p6 := by omega
  have haux : ∀ fuel k, k ≤ e4 →
      checkE4Loop35 c3 s3 p4 p5tail fuel (p4 ^ k) (powerSum p4 k) = true →
      3 ≤ 2 * (c3 * p4 ^ e4 * p5 ^ e5) - s3 * powerSum p4 e4 * powerSum p5 e5 ∧
      s3 * powerSum p4 e4 * powerSum p5 e5 * powerSum p6 e6 -
        2 * (c3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) ∉ M35 := by
    intro fuel
    induction fuel with
    | zero => intro k _ h; simp [checkE4Loop35] at h
    | succ f ih =>
      intro k hke h
      simp only [checkE4Loop35] at h
      by_cases hbig : Nat.ble 1000000000000000000000 (c3 * p4 ^ k * (p4 + 2) * (p4 + 4)) = true
      · rw [Nat.ble_eq] at hbig
        have h1 : c3 * p4 ^ k * (p4 + 2) * (p4 + 4) ≤ c3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left c3 (Nat.pow_le_pow_right hp4.pos hke))
            (le_trans hp5_step (le_self_pow₀ hp5.pos (by omega))))
            (le_trans hp6_step (le_self_pow₀ hp6.pos (by omega)))
        omega
      · rw [if_neg hbig] at h
        by_cases hge : Nat.ble (2 * (c3 * p4 ^ k)) (s3 * powerSum p4 k) = true
        · rw [Nat.ble_eq] at hge
          have hmono := powerSum_ratio_mono (p := p4) hke
          have h1 : 2 * (c3 * p4 ^ k) * p4 ^ e4 ≤ s3 * powerSum p4 k * p4 ^ e4 :=
            Nat.mul_le_mul_right _ hge
          have h2 : s3 * (powerSum p4 k * p4 ^ e4) ≤ s3 * (powerSum p4 e4 * p4 ^ k) :=
            Nat.mul_le_mul_left s3 hmono
          have h3 : s3 * powerSum p4 e4 * p4 ^ k < 2 * (c3 * p4 ^ e4) * p4 ^ k :=
            Nat.mul_lt_mul_of_pos_right hc4_def (pow_pos hp4.pos k)
          linarith
        · rw [if_neg hge] at h
          simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at h
          by_cases hkeq : k = e4
          · subst hkeq
            rcases h.1 with ((h3 | h5) | hgcd) | hp5chk
            · exact absurd h3 hnd3_4
            · exact absurd h5 hnd5_4
            · exact gcdOk35_sound
                (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)
                (by rw [show 2 * (c3 * p4 ^ k * p5 ^ e5) = 2 * (c3 * p4 ^ k) * p5 ^ e5 by ring]
                    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)
                hsm_lt
                (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _) _)
                (by rw [show 2 * (c3 * p4 ^ k * p5 ^ e5 * p6 ^ e6) = 2 * (c3 * p4 ^ k) * (p5 ^ e5 * p6 ^ e6) by ring]
                    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _) hgcd
            · set c4 := c3 * p4 ^ k
              set s4 := s3 * powerSum p4 k
              set d4 := 2 * c4 - s4
              have hs4_lt_d4p5 : s4 < d4 * p5 := by
                have h2c : 2 * c4 = s4 + d4 := by omega
                nlinarith only [hc4p5_def, h2c]
              have hp5_lo_b : s4 / d4 + 1 ≤ p5 := by
                have h1 : s4 / d4 < p5 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [mul_comm]; exact hs4_lt_d4p5)
                omega
              have hp5_lo : (if Nat.ble (p4 + 1) (s4 / d4 + 1) then s4 / d4 + 1 else p4 + 1) ≤ p5 := by
                split_ifs <;> omega
              have hp5_hi : p5 ≤ (2 * s4) / d4 + 2 :=
                p5_le_p5hi hp5.two_le hc4_def hc4p5_def hceil5
              exact checkP5Dispatch35_sound hp5 hp6 (by omega) hp56 he5 he6 hp5_lo hp5_hi
                hp5_tail hp5_tail_pw hp5_tail_le22 h68_sm hsm_lt hn21 hab hnd3_5 hnd5_5 hp5chk
          · have hnext : checkE4Loop35 c3 s3 p4 p5tail f (p4 ^ (k + 1)) (powerSum p4 (k + 1)) = true := by
              rw [← (pow_succ p4 k).symm, ← (powerSum_succ_eq p4 k).symm]; exact h.2
            exact ih (k + 1) (by omega) hnext
  exact haux fuel 1 he4 hchk

private lemma checkP4List35_sound {c3 s3 p4lo p4 p5 p6 e4 e5 e6 : ℕ}
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp4_11 : 11 ≤ p4) (h45 : p4 < p5) (hp56 : p5 + 2 ≤ p6)
    (hp4_lo : p4lo ≤ p4) (hp4_lo_ge2 : 2 ≤ p4lo)
    (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (h68_sm : 68 ≤ s3 * powerSum p4 e4 * powerSum p5 e5)
    (hc4_def : s3 * powerSum p4 e4 < 2 * (c3 * p4 ^ e4))
    (hc4p5_def : s3 * powerSum p4 e4 * (p5 + 1) < 2 * (c3 * p4 ^ e4 * p5))
    (hsm_lt : s3 * powerSum p4 e4 * powerSum p5 e5 < 2 * (c3 * p4 ^ e4 * p5 ^ e5))
    (hn21 : c3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 < 10 ^ 21)
    (hab : 2 * (c3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) < s3 * powerSum p4 e4 * powerSum p5 e5 * powerSum p6 e6)
    (hceil4 : ∀ b, 2 ≤ b → b ≤ p4 → 2 * c3 * (b - 1) * (b + 1) * (b + 3) < s3 * b * (b + 2) * (b + 4))
    (hceil5 : 2 * (c3 * p4 ^ e4) * (p5 - 1) * (p5 + 1) < (s3 * powerSum p4 e4) * p5 * (p5 + 2))
    (hnd3_4 : powerSum p4 e4 % 3 ≠ 0) (hnd5_4 : powerSum p4 e4 % 5 ≠ 0)
    (hnd3_5 : powerSum p5 e5 % 3 ≠ 0) (hnd5_5 : powerSum p5 e5 % 5 ≠ 0)
    (hchk : checkP4List35 c3 s3 p4lo primes11To2200 = true) :
    3 ≤ 2 * (c3 * p4 ^ e4 * p5 ^ e5) - s3 * powerSum p4 e4 * powerSum p5 e5 ∧
    s3 * powerSum p4 e4 * powerSum p5 e5 * powerSum p6 e6 -
      2 * (c3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) ∉ M35 := by
  have hp5_step : p4 + 2 ≤ p5 := odd_prime_step hp4 hp5 (by omega) h45
  have hp6_step : p4 + 4 ≤ p6 := by omega
  have hle22_all : ∀ x ∈ primes11To2200, x ≤ 2201 := by
    have h : primes11To2200.all (fun x => decide (x ≤ 2201)) = true := by decide +kernel
    simp only [List.all_eq_true, decide_eq_true_eq] at h; exact h
  have haux : ∀ (ps : List ℕ), ps.Pairwise (· < ·) → (∀ x ∈ ps, x ≤ 2201) →
      (p4 ≤ 2201 → p4 ∈ ps) → (p5 ≤ 2201 → p5 ∈ ps) →
      checkP4List35 c3 s3 p4lo ps = true →
      3 ≤ 2 * (c3 * p4 ^ e4 * p5 ^ e5) - s3 * powerSum p4 e4 * powerSum p5 e5 ∧
      s3 * powerSum p4 e4 * powerSum p5 e5 * powerSum p6 e6 -
        2 * (c3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) ∉ M35 := by
    intro ps
    induction ps with
    | nil =>
      intro _ _ hmem4 _ h
      simp only [checkP4List35, Bool.or_eq_true, Nat.ble_eq] at h
      have hp4_2201 : 2201 ≤ p4 := by by_contra! hlt; exact absurd (hmem4 (by omega)) (by simp)
      rcases h with hlim | hbd
      · have h1 : c3 * 2201 * 2203 * 2205 ≤ c3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left c3
            (le_trans hp4_2201 (le_self_pow₀ hp4.pos (by omega))))
            (le_trans (by omega : 2203 ≤ p5) (le_self_pow₀ hp5.pos (by omega))))
            (le_trans (by omega : 2205 ≤ p6) (le_self_pow₀ hp6.pos (by omega)))
        omega
      · have := hceil4 2201 (by decide) hp4_2201
        omega
    | cons q rest ih =>
      intro hpw hle22 hmem4 hmem5 h
      simp only [checkP4List35] at h
      have hpw' := List.pairwise_cons.mp hpw
      have hq22 : q ≤ 2201 := hle22 q (by simp)
      have hrest22 : ∀ x ∈ rest, x ≤ 2201 := fun x hx => hle22 x (by simp [hx])
      by_cases hqlo : Nat.ble (q + 1) p4lo = true
      · rw [if_pos hqlo] at h; rw [Nat.ble_eq] at hqlo
        exact ih hpw'.2 hrest22
          (fun h22 => (List.mem_cons.mp (hmem4 h22)).resolve_left (by omega))
          (fun h22 => (List.mem_cons.mp (hmem5 h22)).resolve_left (by omega)) h
      · rw [if_neg hqlo] at h
        have hq_le_p4 : q ≤ p4 := by
          by_contra! hgt
          have h22 : p4 ≤ 2201 := by omega
          rcases List.mem_cons.mp (hmem4 h22) with rfl | hrest
          · omega
          · have := hpw'.1 p4 hrest; omega
        have hnot_lim : ¬ Nat.ble 1000000000000000000000 (c3 * q * (q + 2) * (q + 4)) = true := by
          rw [Nat.ble_eq]
          have : c3 * q * (q + 2) * (q + 4) ≤ c3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left c3
              (le_trans hq_le_p4 (le_self_pow₀ hp4.pos (by omega))))
              (le_trans (by omega : q + 2 ≤ p5) (le_self_pow₀ hp5.pos (by omega))))
              (le_trans (by omega : q + 4 ≤ p6) (le_self_pow₀ hp6.pos (by omega)))
          omega
        have hq2 : 2 ≤ q := by
          rw [Nat.ble_eq] at hqlo; omega
        have hnot_bd : ¬ Nat.ble (s3 * q * (q + 2) * (q + 4)) (2 * c3 * (q - 1) * (q + 1) * (q + 3)) = true := by
          rw [Nat.ble_eq]
          have := hceil4 q hq2 hq_le_p4
          omega
        rw [if_neg hnot_lim, if_neg hnot_bd, Bool.and_eq_true] at h
        by_cases hqp : q = p4
        · subst hqp
          have hmem5_rest : p5 ≤ 2201 → p5 ∈ rest := fun h22 =>
            (List.mem_cons.mp (hmem5 h22)).resolve_left (by omega)
          have hchk' : checkE4Loop35 c3 s3 q rest 25 (q ^ 1) (powerSum q 1) = true := by
            rw [pow_one, show powerSum q 1 = 1 + q by simp [powerSum]]; exact h.1
          exact checkE4Loop35_sound hp4 hp5 hp6 hp4_11 h45 hp56 he4 he5 he6
            hmem5_rest hpw'.2 hrest22 h68_sm hc4_def hc4p5_def hsm_lt hn21 hab hceil5
            hnd3_4 hnd5_4 hnd3_5 hnd5_5 hchk'
        · exact ih hpw'.2 hrest22
            (fun h22 => (List.mem_cons.mp (hmem4 h22)).resolve_left (by omega))
            (fun h22 => (List.mem_cons.mp (hmem5 h22)).resolve_left (by omega)) h.2
  exact haux primes11To2200 (strictlySorted_pairwise primes11To2200_sorted_chk) hle22_all
    (fun h22 => mem_primes11To2200 hp4 hp4_11 h22)
    (fun h22 => mem_primes11To2200 hp5 (by omega) h22) hchk

set_option maxHeartbeats 800000 in
private lemma h2_check35_conseq {n p3 p4 p5 p6 e1 e2 e3 e4 e5 e6 : ℕ}
    (hn21 : n < 10 ^ 21) (ha : n.Abundant)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (he1 : 2 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hp3_in : p3 ∈ [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53])
    (hn : n = 3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6)
    (hdef_c3 : (3 ^ e1 * 5 ^ e2 * p3 ^ e3).Deficient)
    (hdef_c4 : (3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4).Deficient)
    (hdef_m : (3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5).Deficient)
    (hdef_c3p4 : (3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4).Deficient)
    (hdef_c4p5 : (3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5).Deficient) :
    (3 ≤ 2 * (3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) -
      ∑ d ∈ (3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5).divisors, d) ∧
    ((∑ d ∈ n.divisors, d) - 2 * n ∉ M35) := by
  set c3 := 3 ^ e1 * 5 ^ e2 * p3 ^ e3
  set c4 := c3 * p4 ^ e4
  set m := c4 * p5 ^ e5
  set s3 := ∑ d ∈ c3.divisors, d
  set s4 := ∑ d ∈ c4.divisors, d
  set sm := ∑ d ∈ m.divisors, d
  set sn := ∑ d ∈ n.divisors, d
  have hp3_11 : 11 ≤ p3 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp3_in
    rcases hp3_in with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have h3m : 3 ∣ m := by
    dsimp only [m, c4, c3]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _) _) _) _
  have h5m : 5 ∣ m := by
    dsimp only [m, c4, c3]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self 5 (by omega)) _) _) _) _
  have h3n : 3 ∣ n := by rw [hn]; exact dvd_mul_of_dvd_left h3m _
  have h5n : 5 ∣ n := by rw [hn]; exact dvd_mul_of_dvd_left h5m _
  have hsm_lt : sm < 2 * m := deficient_sum_divisors hdef_m
  have hsn_gt : 2 * n < sn := Nat.abundant_iff_sum_divisors.mp ha
  have hsm_dvd_sn : sm ∣ sn := by
    have hcop6 : m.Coprime (p6 ^ e6) := by
      have hcop : ∀ a : ℕ, a.Prime → a < p6 → a.Coprime p6 := fun a ha hlt =>
        (ha.coprime_iff_not_dvd).mpr (fun hd => by have := (Nat.prime_dvd_prime_iff_eq ha hp6).mp hd; omega)
      exact (((((hcop 3 (by decide) (by omega)).pow _ _).mul_left
        ((hcop 5 (by decide) (by omega)).pow _ _)).mul_left
        ((hcop p3 hp3 (by omega)).pow _ _)).mul_left
        ((hcop p4 hp4 (by omega)).pow _ _)).mul_left ((hcop p5 hp5 h56).pow _ _)
    have hsn_mul : sn = sm * powerSum p6 e6 := by
      change ∑ d ∈ n.divisors, d = _
      rw [hn, show 3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 = m * p6 ^ e6 from rfl,
        hcop6.sum_divisors_mul, powerSum_eq_sigma hp6]
    exact ⟨powerSum p6 e6, hsn_mul⟩
  have hdiv_3_elim : 3 ∣ sn → sn - 2 * n ∉ M35 := fun h3s hmem => by
    have hd : 3 ∣ sn - 2 * n := Nat.dvd_sub h3s (dvd_mul_of_dvd_right h3n 2)
    have hmod : (sn - 2 * n) % 3 = 0 := Nat.mod_eq_zero_of_dvd hd
    simp only [M35, List.mem_cons, List.not_mem_nil, or_false] at hmem
    omega
  have hdiv_5_elim : 5 ∣ sn → sn - 2 * n ∉ M35 := fun h5s hmem => by
    have hd : 5 ∣ sn - 2 * n := Nat.dvd_sub h5s (dvd_mul_of_dvd_right h5n 2)
    have hmod : (sn - 2 * n) % 5 = 0 := Nat.mod_eq_zero_of_dvd hd
    simp only [M35, List.mem_cons, List.not_mem_nil, or_false] at hmem
    omega
  by_cases h35m : 3 ∣ sm ∨ 5 ∣ sm
  · rcases h35m with h3sm | h5sm
    · refine ⟨?_, hdiv_3_elim (dvd_trans h3sm hsm_dvd_sn)⟩
      obtain ⟨a, ha'⟩ := h3m; obtain ⟨b, hb'⟩ := h3sm; omega
    · refine ⟨?_, hdiv_5_elim (dvd_trans h5sm hsm_dvd_sn)⟩
      obtain ⟨a, ha'⟩ := h5m; obtain ⟨b, hb'⟩ := h5sm; omega
  · push_neg at h35m
    obtain ⟨h3nsm, h5nsm⟩ := h35m
    -- Now 3 ∤ sm and 5 ∤ sm! Use chk35_p3!
    have hs3_eq : s3 = powerSum 3 e1 * powerSum 5 e2 * powerSum p3 e3 :=
      sigma_eq_prod_three (by decide) (by decide) hp3 (by decide) (by omega) rfl
    have hs4_eq : s4 = powerSum 3 e1 * powerSum 5 e2 * powerSum p3 e3 * powerSum p4 e4 :=
      sigma_eq_prod_four (by decide) (by decide) hp3 hp4 (by decide) (by omega) h34 rfl
    have hsm_eq : sm = powerSum 3 e1 * powerSum 5 e2 * powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5 :=
      sigma_eq_prod_five (by decide) (by decide) hp3 hp4 hp5 (by decide) (by omega) h34 h45 rfl
    have hsn_eq : sn = powerSum 3 e1 * powerSum 5 e2 * powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5 * powerSum p6 e6 :=
      sigma_eq_prod_six (by decide) (by decide) hp3 hp4 hp5 hp6 (by decide) (by omega) h34 h45 h56 hn
    have hnd5_1 : powerSum 3 e1 % 5 ≠ 0 := fun h0 => h5nsm (by
      rw [hsm_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h0) _) _) _) _)
    have hnd3_2 : powerSum 5 e2 % 3 ≠ 0 := fun h0 => h3nsm (by
      rw [hsm_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _) _) _)
    have hnd3_3 : powerSum p3 e3 % 3 ≠ 0 := fun h0 => h3nsm (by
      rw [hsm_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _) _)
    have hnd5_3 : powerSum p3 e3 % 5 ≠ 0 := fun h0 => h5nsm (by
      rw [hsm_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _) _)
    have hnd3_4 : powerSum p4 e4 % 3 ≠ 0 := fun h0 => h3nsm (by
      rw [hsm_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _)
    have hnd5_4 : powerSum p4 e4 % 5 ≠ 0 := fun h0 => h5nsm (by
      rw [hsm_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _)
    have hnd3_5 : powerSum p5 e5 % 3 ≠ 0 := fun h0 => h3nsm (by
      rw [hsm_eq]; exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _)
    have hnd5_5 : powerSum p5 e5 % 5 ≠ 0 := fun h0 => h5nsm (by
      rw [hsm_eq]; exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _)
    have he2_even : e2 % 2 = 0 := by
      have := powerSum_5_mod3 e2
      by_cases hev : e2 % 2 = 0
      · exact hev
      · simp [hev] at this; exact absurd this hnd3_2
    have he2_ge2 : 2 ≤ e2 := by omega
    have hchk1 : checkE1Loop35 p3 45 (3 ^ 2) (powerSum 3 2) = true := by
      rw [show (3 : ℕ) ^ 2 = 9 by decide, show powerSum 3 2 = 13 by decide]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp3_in
      rcases hp3_in with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk35_11
      · exact chk35_13
      · exact chk35_17
      · exact chk35_19
      · exact chk35_23
      · exact chk35_29
      · exact chk35_31
      · exact chk35_37
      · exact chk35_41
      · exact chk35_43
      · exact chk35_47
      · exact chk35_53
    have hp4_step : p3 + 2 ≤ p4 := odd_prime_step hp3 hp4 (by omega) h34
    have hp5_step : p4 + 2 ≤ p5 := odd_prime_step hp4 hp5 (by omega) h45
    have hp6_step : p5 + 2 ≤ p6 := odd_prime_step hp5 hp6 (by omega) h56
    have h68_sm : 68 ≤ sm := by
      rw [hsm_eq]
      have h1 : 13 ≤ powerSum 3 e1 := by
        have := powerSum_ratio_mono (p := 3) he1
        have h9 : (3 : ℕ) ^ 2 = 9 := by decide
        have h13 : powerSum 3 2 = 13 := by decide
        have h3e : 9 ≤ 3 ^ e1 := by rw [← h9]; exact Nat.pow_le_pow_right (by decide) he1
        nlinarith
      have h2 : 31 ≤ powerSum 5 e2 := by
        have := powerSum_ratio_mono (p := 5) he2_ge2
        have h25 : (5 : ℕ) ^ 2 = 25 := by decide
        have h31 : powerSum 5 2 = 31 := by decide
        have h5e : 25 ≤ 5 ^ e2 := by rw [← h25]; exact Nat.pow_le_pow_right (by decide) he2_ge2
        nlinarith
      have h12 : 13 * 31 ≤ powerSum 3 e1 * powerSum 5 e2 := Nat.mul_le_mul h1 h2
      have hp : 1 ≤ powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5 :=
        Nat.mul_pos (Nat.mul_pos (powerSum_pos _ _) (powerSum_pos _ _)) (powerSum_pos _ _)
      rw [show powerSum 3 e1 * powerSum 5 e2 * powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5 =
        (powerSum 3 e1 * powerSum 5 e2) * (powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5) by ring]
      nlinarith
    have hc3_lt : s3 < 2 * c3 := deficient_sum_divisors hdef_c3
    have hc4_lt : s4 < 2 * c4 := deficient_sum_divisors hdef_c4
    have hc3p4_lt : s3 * (p4 + 1) < 2 * (c3 * p4) := by
      have h1 := deficient_sum_divisors hdef_c3p4
      have hcop4 : c3.Coprime p4 := by
        have hcop : ∀ a : ℕ, a.Prime → a < p4 → a.Coprime p4 := fun a ha hlt =>
          (ha.coprime_iff_not_dvd).mpr (fun hd => by have := (Nat.prime_dvd_prime_iff_eq ha hp4).mp hd; omega)
        exact (((hcop 3 (by decide) (by omega)).pow_left _).mul_left
          ((hcop 5 (by decide) (by omega)).pow_left _)).mul_left ((hcop p3 hp3 h34).pow_left _)
      have hsig : ∑ d ∈ (c3 * p4).divisors, d = s3 * (p4 + 1) := by
        rw [hcop4.sum_divisors_mul, show ∑ d ∈ p4.divisors, d = p4 + 1 by
          rw [hp4.divisors, Finset.sum_pair hp4.ne_one.symm]; omega]
      rw [hsig] at h1; exact h1
    have hc4p5_lt : s4 * (p5 + 1) < 2 * (c4 * p5) := by
      have h1 := deficient_sum_divisors hdef_c4p5
      have hcop5 : c4.Coprime p5 := by
        have hcop : ∀ a : ℕ, a.Prime → a < p5 → a.Coprime p5 := fun a ha hlt =>
          (ha.coprime_iff_not_dvd).mpr (fun hd => by have := (Nat.prime_dvd_prime_iff_eq ha hp5).mp hd; omega)
        exact ((((hcop 3 (by decide) (by omega)).pow_left _).mul_left
          ((hcop 5 (by decide) (by omega)).pow_left _)).mul_left
          ((hcop p3 hp3 (by omega)).pow_left _)).mul_left ((hcop p4 hp4 h45).pow_left _)
      have hsig : ∑ d ∈ (c4 * p5).divisors, d = s4 * (p5 + 1) := by
        rw [hcop5.sum_divisors_mul, show ∑ d ∈ p5.divisors, d = p5 + 1 by
          rw [hp5.divisors, Finset.sum_pair hp5.ne_one.symm]; omega]
      rw [hsig] at h1; exact h1
    have hceil4 : ∀ b, 2 ≤ b → b ≤ p4 → 2 * c3 * (b - 1) * (b + 1) * (b + 3) < s3 * b * (b + 2) * (b + 4) := by
      intro b hb2 hbp4
      have hcop_t : c3.Coprime (p4 ^ e4 * p5 ^ e5 * p6 ^ e6) := by
        have hcop : ∀ a q : ℕ, a.Prime → q.Prime → a < q → a.Coprime q := fun a q ha hq hlt =>
          (ha.coprime_iff_not_dvd).mpr (fun hd => by have := (Nat.prime_dvd_prime_iff_eq ha hq).mp hd; omega)
        have hf : ∀ q e, q.Prime → p3 < q → c3.Coprime (q ^ e) := fun q e hq hlt =>
          (((hcop 3 q (by decide) hq (by omega)).pow _ _).mul_left
            ((hcop 5 q (by decide) hq (by omega)).pow _ _)).mul_left ((hcop p3 q hp3 hq hlt).pow _ _)
        exact ((hf p4 e4 hp4 h34).mul_right (hf p5 e5 hp5 (by omega))).mul_right (hf p6 e6 hp6 (by omega))
      have hn3 : n = c3 * (p4 ^ e4 * p5 ^ e5 * p6 ^ e6) := by rw [hn]; dsimp only [c3]; ring
      have h := ceil_bound_c3_tail ha hp4 hp5 hp6 h45 h56 hcop_t (rfl : ∑ d ∈ c3.divisors, d = s3) hn3
        hb2 hbp4 (by omega : 2 ≤ b + 2) (by omega) (by omega : 2 ≤ b + 4) (by omega)
      simpa only [show b + 2 - 1 = b + 1 by omega, show b + 4 - 1 = b + 3 by omega] using h
    have hceil5 : 2 * c4 * (p5 - 1) * (p5 + 1) < s4 * p5 * (p5 + 2) := by
      have hcop_t : c4.Coprime (p5 ^ e5 * p6 ^ e6) := by
        have hcop : ∀ a q : ℕ, a.Prime → q.Prime → a < q → a.Coprime q := fun a q ha hq hlt =>
          (ha.coprime_iff_not_dvd).mpr (fun hd => by have := (Nat.prime_dvd_prime_iff_eq ha hq).mp hd; omega)
        have hf : ∀ q e, q.Prime → p4 < q → c4.Coprime (q ^ e) := fun q e hq hlt =>
          ((((hcop 3 q (by decide) hq (by omega)).pow _ _).mul_left
            ((hcop 5 q (by decide) hq (by omega)).pow _ _)).mul_left
            ((hcop p3 q hp3 hq (by omega)).pow _ _)).mul_left ((hcop p4 q hp4 hq hlt).pow _ _)
        exact (hf p5 e5 hp5 h45).mul_right (hf p6 e6 hp6 (by omega))
      have hn4 : n = c4 * (p5 ^ e5 * p6 ^ e6) := by rw [hn]; dsimp only [c4, c3]; ring
      have h := ceil_bound_c4_tail ha hp5 hp6 h56 hcop_t (rfl : ∑ d ∈ c4.divisors, d = s4) hn4
        hp5.two_le le_rfl (by omega : 2 ≤ p5 + 2) hp6_step
      simpa only [show p5 + 2 - 1 = p5 + 1 by omega] using h
    have hceil2 : 2 * (3 ^ e1 * 5 ^ e2) * (p3 - 1) * (p3 + 1) * (p3 + 3) * (p3 + 5) <
        (powerSum 3 e1 * powerSum 5 e2) * p3 * (p3 + 2) * (p3 + 4) * (p3 + 6) := by
      have hgt := hsn_gt; rw [hsn_eq] at hgt
      have hDpos : 0 < (p3 - 1) * (p3 + 1) * (p3 + 3) * (p3 + 5) := by
        apply Nat.mul_pos; apply Nat.mul_pos; apply Nat.mul_pos; all_goals omega
      have hmul := Nat.mul_lt_mul_of_pos_right hgt hDpos
      have hc3' := powerSum_step_le_ceil (p := p3) (b := p3) (e := e3) hp3.two_le le_rfl
      have hc4' := powerSum_step_le_ceil (p := p4) (b := p3 + 2) (e := e4) (by omega) hp4_step
      have hc5' := powerSum_step_le_ceil (p := p5) (b := p3 + 4) (e := e5) (by omega) (by omega)
      have hc6' := powerSum_step_le_ceil (p := p6) (b := p3 + 6) (e := e6) (by omega) (by omega)
      rw [show p3 + 2 - 1 = p3 + 1 by omega] at hc4'
      rw [show p3 + 4 - 1 = p3 + 3 by omega] at hc5'
      rw [show p3 + 6 - 1 = p3 + 5 by omega] at hc6'
      have hprod :
          (powerSum 3 e1 * powerSum 5 e2 * powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5 * powerSum p6 e6) *
            ((p3 - 1) * (p3 + 1) * (p3 + 3) * (p3 + 5)) ≤
          ((powerSum 3 e1 * powerSum 5 e2) * p3 * (p3 + 2) * (p3 + 4) * (p3 + 6)) *
            (p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) := by
        have hL : (powerSum 3 e1 * powerSum 5 e2 * powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5 * powerSum p6 e6) *
            ((p3 - 1) * (p3 + 1) * (p3 + 3) * (p3 + 5)) =
            (powerSum 3 e1 * powerSum 5 e2) * (powerSum p3 e3 * (p3 - 1)) * (powerSum p4 e4 * (p3 + 1)) *
              (powerSum p5 e5 * (p3 + 3)) * (powerSum p6 e6 * (p3 + 5)) := by ring
        have hR : ((powerSum 3 e1 * powerSum 5 e2) * p3 * (p3 + 2) * (p3 + 4) * (p3 + 6)) *
            (p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) =
            (powerSum 3 e1 * powerSum 5 e2) * (p3 * p3 ^ e3) * ((p3 + 2) * p4 ^ e4) *
              ((p3 + 4) * p5 ^ e5) * ((p3 + 6) * p6 ^ e6) := by ring
        rw [hL, hR]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_left _ hc3') hc4') hc5') hc6'
      have hlt := lt_of_lt_of_le hmul hprod
      have hL2 : 2 * n * ((p3 - 1) * (p3 + 1) * (p3 + 3) * (p3 + 5)) =
          (2 * (3 ^ e1 * 5 ^ e2) * (p3 - 1) * (p3 + 1) * (p3 + 3) * (p3 + 5)) *
            (p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) := by rw [hn]; ring
      rw [hL2] at hlt
      exact Nat.lt_of_mul_lt_mul_right hlt
    -- Walk down checkE1Loop35 -> checkE2Loop35 -> checkE3Loop35 -> checkP4List35_sound!
    have haux3 : ∀ fuel k, k ≤ e3 →
        checkE3Loop35 (3 ^ e1 * 5 ^ e2) (powerSum 3 e1 * powerSum 5 e2) p3 fuel (p3 ^ k) (powerSum p3 k) = true →
        3 ≤ 2 * m - sm ∧ sn - 2 * n ∉ M35 := by
      intro fuel
      induction fuel with
      | zero => intro k _ h; simp [checkE3Loop35] at h
      | succ f ih =>
        intro k hke h
        simp only [checkE3Loop35] at h
        by_cases hbig : Nat.ble 1000000000000000000000
            (3 ^ e1 * 5 ^ e2 * p3 ^ k * (p3 + 2) * (p3 + 4) * (p3 + 6)) = true
        · rw [Nat.ble_eq] at hbig
          have : 3 ^ e1 * 5 ^ e2 * p3 ^ k * (p3 + 2) * (p3 + 4) * (p3 + 6) ≤ n := by
            rw [hn]
            exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _
              (Nat.pow_le_pow_right hp3.pos hke))
              (le_trans hp4_step (le_self_pow₀ hp4.pos (by omega))))
              (le_trans (by omega : p3 + 4 ≤ p5) (le_self_pow₀ hp5.pos (by omega))))
              (le_trans (by omega : p3 + 6 ≤ p6) (le_self_pow₀ hp6.pos (by omega)))
          omega
        · rw [if_neg hbig] at h
          by_cases hge : Nat.ble (2 * (3 ^ e1 * 5 ^ e2 * p3 ^ k))
              (powerSum 3 e1 * powerSum 5 e2 * powerSum p3 k) = true
          · rw [Nat.ble_eq] at hge
            have hmono := powerSum_ratio_mono (p := p3) hke
            have h1 : 2 * (3 ^ e1 * 5 ^ e2 * p3 ^ k) * p3 ^ e3 ≤
                powerSum 3 e1 * powerSum 5 e2 * powerSum p3 k * p3 ^ e3 := Nat.mul_le_mul_right _ hge
            have h2 : (powerSum 3 e1 * powerSum 5 e2) * (powerSum p3 k * p3 ^ e3) ≤
                (powerSum 3 e1 * powerSum 5 e2) * (powerSum p3 e3 * p3 ^ k) :=
              Nat.mul_le_mul_left _ hmono
            have h3 : s3 * p3 ^ k < 2 * c3 * p3 ^ k := Nat.mul_lt_mul_of_pos_right hc3_lt (pow_pos hp3.pos k)
            rw [hs3_eq] at h3
            dsimp only [c3] at h3
            linarith
          · rw [if_neg hge] at h
            simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at h
            by_cases hkeq : k = e3
            · subst hkeq
              rcases h.1 with ((h3 | h5) | hgcd) | hp4chk
              · exact absurd h3 hnd3_3
              · exact absurd h5 hnd5_3
              · exact gcdOk35_sound
                  (by rw [hsm_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _) _)
                  (by rw [show 2 * m = 2 * c3 * (p4 ^ e4 * p5 ^ e5) by dsimp only [m, c4, c3]; ring]
                      exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)
                  hsm_lt
                  (by rw [hsn_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _) _) _)
                  (by rw [show 2 * n = 2 * c3 * (p4 ^ e4 * p5 ^ e5 * p6 ^ e6) by rw [hn]; dsimp only [c3]; ring]
                      exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _) hgcd
              · set d3 := 2 * c3 - s3
                have hs3_lt_d3p4 : s3 < d3 * p4 := by
                  have h2c : 2 * c3 = s3 + d3 := by omega
                  nlinarith only [hc3p4_lt, h2c]
                have hp4_lo_b : s3 / d3 + 1 ≤ p4 := by
                  have h1 : s3 / d3 < p4 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [mul_comm]; exact hs3_lt_d3p4)
                  omega
                have hp4_lo : (if Nat.ble (p3 + 1) (s3 / d3 + 1) then s3 / d3 + 1 else p3 + 1) ≤ p4 := by
                  split_ifs <;> omega
                have hp4_lo_ge2 : 2 ≤ (if Nat.ble (p3 + 1) (s3 / d3 + 1) then s3 / d3 + 1 else p3 + 1) := by
                  split_ifs with hble
                  · rw [Nat.ble_eq] at hble; omega
                  · omega
                have hp56_s : p5 + 2 ≤ p6 := odd_prime_step hp5 hp6 (by omega) h56
                have hres := checkP4List35_sound (c3 := c3) (s3 := s3) hp4 hp5 hp6 (by omega) h45 hp56_s
                  hp4_lo hp4_lo_ge2 he4 he5 he6
                  (by rw [hs3_eq, ← hsm_eq]; exact h68_sm)
                  (by rw [hs3_eq, ← hs4_eq]; exact hc4_lt)
                  (by rw [hs3_eq, ← hs4_eq]; exact hc4p5_lt)
                  (by rw [hs3_eq, ← hsm_eq]; exact hsm_lt)
                  (by rw [← hn]; exact hn21)
                  (by rw [hs3_eq, ← hsn_eq, ← hn]; exact hsn_gt)
                  hceil4 (by rw [hs3_eq, ← hs4_eq]; exact hceil5)
                  hnd3_4 hnd5_4 hnd3_5 hnd5_5
                  (by simpa [c3, s3, hs3_eq, d3] using hp4chk)
                simpa [m, c4, c3, sm, sn, hsm_eq, hsn_eq, hs3_eq, hn] using hres
            · have hnext : checkE3Loop35 (3 ^ e1 * 5 ^ e2) (powerSum 3 e1 * powerSum 5 e2) p3 f
                (p3 ^ (k + 1)) (powerSum p3 (k + 1)) = true := by
                rw [← (pow_succ p3 k).symm, ← (powerSum_succ_eq p3 k).symm]; exact h.2
              exact ih (k + 1) (by omega) hnext
    have haux2 : ∀ fuel k, 2 * k ≤ e2 →
        checkE2Loop35 (3 ^ e1) (powerSum 3 e1) p3 fuel (5 ^ (2 * k)) (powerSum 5 (2 * k)) = true →
        3 ≤ 2 * m - sm ∧ sn - 2 * n ∉ M35 := by
      intro fuel
      induction fuel with
      | zero => intro k _ h; simp [checkE2Loop35] at h
      | succ f ih =>
        intro k hke h
        simp only [checkE2Loop35] at h
        by_cases hbig : Nat.ble 1000000000000000000000
            (3 ^ e1 * 5 ^ (2 * k) * p3 * (p3 + 2) * (p3 + 4) * (p3 + 6)) = true
        · rw [Nat.ble_eq] at hbig
          have : 3 ^ e1 * 5 ^ (2 * k) * p3 * (p3 + 2) * (p3 + 4) * (p3 + 6) ≤ n := by
            rw [hn]
            exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hke))
              (le_self_pow₀ hp3.pos (by omega)))
              (le_trans hp4_step (le_self_pow₀ hp4.pos (by omega))))
              (le_trans (by omega : p3 + 4 ≤ p5) (le_self_pow₀ hp5.pos (by omega))))
              (le_trans (by omega : p3 + 6 ≤ p6) (le_self_pow₀ hp6.pos (by omega)))
          omega
        · rw [if_neg hbig, Bool.and_eq_true] at h
          by_cases hkeq : 2 * k = e2
          · rw [hkeq] at h
            by_cases hgcd : gcdOk35 (Nat.gcd (powerSum 3 e1 * powerSum 5 e2) (2 * (3 ^ e1 * 5 ^ e2))) = true
            · exact gcdOk35_sound
                (by rw [hsm_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _) _) _)
                (by rw [show 2 * m = 2 * (3 ^ e1 * 5 ^ e2) * (p3 ^ e3 * p4 ^ e4 * p5 ^ e5) by dsimp only [m, c4, c3]; ring]
                    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)
                hsm_lt
                (by rw [hsn_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _) _) _) _)
                (by rw [show 2 * n = 2 * (3 ^ e1 * 5 ^ e2) * (p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) by rw [hn]; ring]
                    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _) hgcd
            · have hnot_cond : ¬ (gcdOk35 (Nat.gcd (powerSum 3 e1 * powerSum 5 e2) (2 * (3 ^ e1 * 5 ^ e2))) ||
                Nat.ble (powerSum 3 e1 * powerSum 5 e2 * p3 * (p3 + 2) * (p3 + 4) * (p3 + 6))
                  (2 * (3 ^ e1 * 5 ^ e2) * (p3 - 1) * (p3 + 1) * (p3 + 3) * (p3 + 5))) = true := by
                rw [Bool.or_eq_true, Nat.ble_eq]; rintro (h1 | h2)
                · exact hgcd h1
                · omega
              have h3chk := h.1
              rw [if_neg hnot_cond] at h3chk
              have h3chk' : checkE3Loop35 (3 ^ e1 * 5 ^ e2) (powerSum 3 e1 * powerSum 5 e2) p3 30 (p3 ^ 1) (powerSum p3 1) = true := by
                rw [pow_one, show powerSum p3 1 = 1 + p3 by simp [powerSum]]; exact h3chk
              exact haux3 30 1 he3 h3chk'
          · have hnext : checkE2Loop35 (3 ^ e1) (powerSum 3 e1) p3 f (5 ^ (2 * (k + 1))) (powerSum 5 (2 * (k + 1))) = true := by
              have h1 : 5 ^ (2 * k) * 25 = 5 ^ (2 * (k + 1)) := by
                rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; norm_num
              have h2 : 1 + 5 * (1 + 5 * powerSum 5 (2 * k)) = powerSum 5 (2 * (k + 1)) := by
                rw [show 2 * (k + 1) = 2 * k + 2 by omega, powerSum_add2]
              rw [← h1, ← h2]; exact h.2
            exact ih (k + 1) (by omega) hnext
    have haux1 : ∀ fuel k, 2 ≤ k → k ≤ e1 →
        checkE1Loop35 p3 fuel (3 ^ k) (powerSum 3 k) = true →
        3 ≤ 2 * m - sm ∧ sn - 2 * n ∉ M35 := by
      intro fuel
      induction fuel with
      | zero => intro k _ _ h; simp [checkE1Loop35] at h
      | succ f ih =>
        intro k hk2 hke h
        simp only [checkE1Loop35] at h
        by_cases hbig : Nat.ble 1000000000000000000000
            (3 ^ k * 25 * p3 * (p3 + 2) * (p3 + 4) * (p3 + 6)) = true
        · rw [Nat.ble_eq] at hbig
          have h25 : 25 ≤ 5 ^ e2 := by
            calc 25 = 5 ^ 2 := by decide
              _ ≤ 5 ^ e2 := Nat.pow_le_pow_right (by decide) he2_ge2
          have : 3 ^ k * 25 * p3 * (p3 + 2) * (p3 + 4) * (p3 + 6) ≤ n := by
            rw [hn]
            exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hke) h25)
              (le_self_pow₀ hp3.pos (by omega)))
              (le_trans hp4_step (le_self_pow₀ hp4.pos (by omega))))
              (le_trans (by omega : p3 + 4 ≤ p5) (le_self_pow₀ hp5.pos (by omega))))
              (le_trans (by omega : p3 + 6 ≤ p6) (le_self_pow₀ hp6.pos (by omega)))
          omega
        · rw [if_neg hbig, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at h
          by_cases hkeq : k = e1
          · subst hkeq
            rcases h.1 with h5 | h2chk
            · exact absurd h5 hnd5_1
            · have h2chk' : checkE2Loop35 (3 ^ k) (powerSum 3 k) p3 20 (5 ^ (2 * 1)) (powerSum 5 (2 * 1)) = true := by
                rw [show (5 : ℕ) ^ (2 * 1) = 25 by decide, show powerSum 5 (2 * 1) = 31 by decide]; exact h2chk
              exact haux2 20 1 (by omega) h2chk'
          · have hnext : checkE1Loop35 p3 f (3 ^ (k + 1)) (powerSum 3 (k + 1)) = true := by
              rw [← (pow_succ 3 k).symm, ← (powerSum_succ_eq 3 k).symm]; exact h.2
            exact ih (k + 1) (by omega) (by omega) hnext
    exact haux1 45 2 le_rfl he1 hchk1

/- ### Section 5: Branch assembly and main theorem OMA.solution -/

private lemma proper_divisor_deficient {n d : ℕ}
    (hdef : ∀ x ∈ n.properDivisors, x.Deficient) (hdvd : d ∣ n) (hlt : d < n) : d.Deficient :=
  hdef d (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩)

private lemma dense_prime_pow_step {c p e R0 : ℕ} (hc1 : 1 ≤ c) (hR0 : 2 ≤ R0)
    (hp : p.Prime) (hp_le : p ≤ R0 * c)
    (hbase : ∀ x, 1 ≤ x → x ≤ c → ∃ d, d ∣ c ∧ d ≤ x ∧ x ≤ R0 * d) :
    ∀ x, 1 ≤ x → x ≤ c * p ^ e → ∃ d, d ∣ c * p ^ e ∧ d ≤ x ∧ x ≤ (R0 + 1) * d := by
  refine dense_divisors_mul_gen hc1 hR0 (pow_pos hp.pos e) ?_ hbase
  intro q hq
  have hq' := Nat.mem_primeFactors.mp hq
  have hqp : q ∣ p := hq'.1.dvd_of_dvd_pow hq'.2.1
  have hqeq : q = p := (Nat.prime_dvd_prime_iff_eq hq'.1 hp).mp hqp
  omega

private lemma coprime_of_lt_prime {a p : ℕ} (ha : a.Prime) (hp : p.Prime) (hlt : a < p) :
    a.Coprime p :=
  (ha.coprime_iff_not_dvd).mpr (fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq ha hp).mp hd; omega)

/- Common Part B tail: given c3 coverage & density (<= 4), scale c3 -> c4 -> m -> n.Pseudoperfect -/
set_option maxHeartbeats 800000 in
private lemma solve_from_c3_partB {n p3 p4 p5 p6 e1 e2 e3 e4 e5 e6 A : ℕ} {M : List ℕ}
    (hn21 : n < 10 ^ 21) (ha : n.Abundant) (hdef : ∀ d ∈ n.properDivisors, d.Deficient)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (he1 : 2 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hp3_in : p3 ∈ [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53])
    (hn : n = 3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6)
    (hA1 : 1 ≤ A) (hA68 : A ≤ 68)
    (hMlt : ∀ x ∈ M, x < A)
    (hMgap : ∀ t ∈ M, 2 ≤ t ∧ t - 1 ∉ M ∧ t - 2 ∉ M)
    (hsp3_ge : 440 ≤ ∑ d ∈ (3 ^ e1 * 5 ^ e2 * p3 ^ e3).properDivisors, d)
    (h2p4_le : 2 * p4 ≤ (∑ d ∈ (3 ^ e1 * 5 ^ e2 * p3 ^ e3).properDivisors, d) - 2 * A + 1)
    (hcov_c3 : ∀ k, k ≤ (∑ d ∈ (3 ^ e1 * 5 ^ e2 * p3 ^ e3).properDivisors, d) - A → k ∉ M →
      IsSubsetSum (3 ^ e1 * 5 ^ e2 * p3 ^ e3).properDivisors k)
    (hdense_c3 : ∀ x, 1 ≤ x → x ≤ 3 ^ e1 * 5 ^ e2 * p3 ^ e3 →
      ∃ d, d ∣ 3 ^ e1 * 5 ^ e2 * p3 ^ e3 ∧ d ≤ x ∧ x ≤ 4 * d)
    (hd3_m : 3 ≤ 2 * (3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) -
      ∑ d ∈ (3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5).divisors, d)
    (hdeltaM : (∑ d ∈ n.divisors, d) - 2 * n ∉ M) :
    n.Pseudoperfect := by
  set c3 := 3 ^ e1 * 5 ^ e2 * p3 ^ e3
  set c4 := c3 * p4 ^ e4
  set m := c4 * p5 ^ e5
  have hp3_11 : 11 ≤ p3 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp3_in
    rcases hp3_in with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hp4_13 : 13 ≤ p4 := next_prime_ge 12 13 hp4 (by omega) (by decide)
  have hp5_17 : 17 ≤ p5 := next_prime_ge 14 17 hp5 (by omega) (by decide)
  have hp6_19 : 19 ≤ p6 := next_prime_ge 18 19 hp6 (by omega) (by decide)
  have hc3_ge : 495 ≤ c3 := by
    have h1 : 9 ≤ 3 ^ e1 := by calc 9 = 3 ^ 2 := by decide
      _ ≤ 3 ^ e1 := Nat.pow_le_pow_right (by decide) he1
    have h2 : 5 ≤ 5 ^ e2 := le_self_pow₀ (by decide) (by omega)
    have h3 : 11 ≤ p3 ^ e3 := le_trans hp3_11 (le_self_pow₀ hp3.pos (by omega))
    have : 9 * 5 * 11 ≤ c3 := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    omega
  have hc4_ge : 6435 ≤ c4 := by
    have h4 : 13 ≤ p4 ^ e4 := le_trans hp4_13 (le_self_pow₀ hp4.pos (by omega))
    have : 495 * 13 ≤ c4 := Nat.mul_le_mul hc3_ge h4
    omega
  have hm_ge : 109395 ≤ m := by
    have h5 : 17 ≤ p5 ^ e5 := le_trans hp5_17 (le_self_pow₀ hp5.pos (by omega))
    have : 6435 * 17 ≤ m := Nat.mul_le_mul hc4_ge h5
    omega
  have hc3_def : c3.Deficient := proper_divisor_deficient hdef
    (by rw [hn]; exact ⟨p4 ^ e4 * p5 ^ e5 * p6 ^ e6, by dsimp only [c3]; ring⟩)
    (by rw [hn]
        have h1 : 1 < p4 ^ e4 * p5 ^ e5 * p6 ^ e6 :=
          Nat.one_lt_mul_iff.mpr ⟨Nat.mul_pos (pow_pos hp4.pos _) (pow_pos hp5.pos _), pow_pos hp6.pos _,
            Or.inr (one_lt_pow₀ hp6.one_lt (by omega))⟩
        have heq : c3 * (p4 ^ e4 * p5 ^ e5 * p6 ^ e6) = 3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 := by
          dsimp only [c3]; ring
        rw [← heq]; exact lt_mul_of_one_lt_right (by omega) h1)
  have hc4_def : c4.Deficient := proper_divisor_deficient hdef
    (by rw [hn]; exact ⟨p5 ^ e5 * p6 ^ e6, by dsimp only [c4, c3]; ring⟩)
    (by rw [hn]; have h1 : 1 < p5 ^ e5 * p6 ^ e6 := Nat.one_lt_mul_iff.mpr ⟨pow_pos hp5.pos _, pow_pos hp6.pos _,
          Or.inl (one_lt_pow₀ hp5.one_lt (by omega))⟩
        have heq : c4 * (p5 ^ e5 * p6 ^ e6) = 3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 := by
          dsimp only [c4, c3]; ring
        rw [← heq]; exact lt_mul_of_one_lt_right (by omega) h1)
  have hm_def : m.Deficient := proper_divisor_deficient hdef
    (by rw [hn]; exact ⟨p6 ^ e6, rfl⟩)
    (by rw [hn]; exact lt_mul_of_one_lt_right (by omega) (one_lt_pow₀ hp6.one_lt (by omega)))
  have hdef_prev : (m * p6 ^ (e6 - 1)).Deficient := proper_divisor_deficient hdef
    (by rw [hn]
        have h1 : p6 ^ e6 = p6 ^ (e6 - 1) * p6 := by
          cases e6 with | zero => omega | succ j => simp [pow_succ]
        exact ⟨p6, by dsimp only [m, c4, c3]; rw [h1]; ring⟩)
    (by rw [hn]
        have h1 : p6 ^ e6 = p6 ^ (e6 - 1) * p6 := by
          cases e6 with | zero => omega | succ j => simp [pow_succ]
        have heq : 3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 = (m * p6 ^ (e6 - 1)) * p6 := by
          dsimp only [m, c4, c3]; rw [h1]; ring
        rw [heq]; exact lt_mul_of_one_lt_right (Nat.mul_pos (by omega) (pow_pos hp6.pos _)) hp6.one_lt)
  have h3c3 : 3 * c3 ≤ 2 * ∑ d ∈ c3.divisors, d := by
    have hsig : ∑ d ∈ c3.divisors, d = powerSum 3 e1 * powerSum 5 e2 * powerSum p3 e3 :=
      sigma_eq_prod_three (by decide) (by decide) hp3 (by decide) (by omega) rfl
    have h1 : 13 * 3 ^ e1 ≤ 9 * powerSum 3 e1 := by
      have := powerSum_ratio_mono (p := 3) he1
      rw [show powerSum 3 2 = 13 by decide, show (3 : ℕ) ^ 2 = 9 by decide] at this; linarith
    have h2 : 6 * 5 ^ e2 ≤ 5 * powerSum 5 e2 := by
      have := powerSum_ratio_mono (p := 5) he2
      rw [show powerSum 5 1 = 6 by decide, pow_one] at this; linarith
    have h3 : p3 ^ e3 ≤ powerSum p3 e3 := by
      cases e3 with | zero => omega | succ j => simp only [powerSum]; omega
    have hprod' : 78 * (3 ^ e1 * 5 ^ e2 * p3 ^ e3) ≤
        45 * (powerSum 3 e1 * powerSum 5 e2 * powerSum p3 e3) := by
      calc 78 * (3 ^ e1 * 5 ^ e2 * p3 ^ e3) = (13 * 3 ^ e1) * (6 * 5 ^ e2) * p3 ^ e3 := by ring
        _ ≤ (9 * powerSum 3 e1) * (5 * powerSum 5 e2) * powerSum p3 e3 :=
            Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
        _ = 45 * (powerSum 3 e1 * powerSum 5 e2 * powerSum p3 e3) := by ring
    rw [hsig]; dsimp only [c3]; omega
  have hcop4 : p4.Coprime c3 :=
    (((coprime_of_lt_prime (by decide) hp4 (by omega)).symm.pow_right _).mul_right
      ((coprime_of_lt_prime (by decide) hp4 (by omega)).symm.pow_right _)).mul_right
      ((coprime_of_lt_prime hp3 hp4 h34).symm.pow_right _)
  have hsp3_sig : ∑ d ∈ c3.divisors, d = (∑ d ∈ c3.properDivisors, d) + c3 :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hcov_c4 : ∀ k, k ≤ (∑ d ∈ c4.properDivisors, d) - A → k ∉ M → IsSubsetSum c4.properDivisors k := by
    have heq : c4 = p4 ^ e4 * c3 := by dsimp only [c4]; ring
    rw [heq]
    exact properDivisors_covers_fresh_jump hp4 (by omega) hcop4 (by omega) hc3_def hMlt hMgap
      h3c3 (by omega) (by omega) (by omega) (Or.inl h2p4_le) hcov_c3
  have h3c4 : 3 * c4 ≤ 2 * ∑ d ∈ c4.divisors, d := by
    have hsig : ∑ d ∈ c4.divisors, d = (∑ d ∈ c3.divisors, d) * powerSum p4 e4 := by
      dsimp only [c4]; rw [(hcop4.symm.pow_right e4).sum_divisors_mul, powerSum_eq_sigma hp4]
    have h4 : p4 ^ e4 ≤ powerSum p4 e4 := by
      cases e4 with | zero => omega | succ j => simp only [powerSum]; omega
    rw [hsig]; dsimp only [c4]
    calc 3 * (c3 * p4 ^ e4) = (3 * c3) * p4 ^ e4 := by ring
      _ ≤ (2 * ∑ d ∈ c3.divisors, d) * powerSum p4 e4 := Nat.mul_le_mul h3c3 h4
      _ = 2 * ((∑ d ∈ c3.divisors, d) * powerSum p4 e4) := by ring
  have hsp4_ge : 3000 ≤ ∑ d ∈ c4.properDivisors, d := by
    have hsig : ∑ d ∈ c4.divisors, d = (∑ d ∈ c4.properDivisors, d) + c4 :=
      Nat.sum_divisors_eq_sum_properDivisors_add_self
    omega
  obtain ⟨hp5_1, hp5_2, hp5_or⟩ := p5_fresh_jump_bound hn21 ha hp3 hp4 hp5 hp6 h34 h45 h56
    he1 he2 he3 he4 he5 he6 hp3_in hA68 hn hc3_def hc4_def (by dsimp only [c4, c3] at hc4_ge; omega) hsp4_ge
  have hcop5 : p5.Coprime c4 :=
    ((((coprime_of_lt_prime (by decide) hp5 (by omega)).symm.pow_right _).mul_right
      ((coprime_of_lt_prime (by decide) hp5 (by omega)).symm.pow_right _)).mul_right
      ((coprime_of_lt_prime hp3 hp5 (by omega)).symm.pow_right _)).mul_right
      ((coprime_of_lt_prime hp4 hp5 h45).symm.pow_right _)
  have hcov_m : ∀ k, k ≤ (∑ d ∈ m.properDivisors, d) - A → k ∉ M → IsSubsetSum m.properDivisors k := by
    have heq : m = p5 ^ e5 * c4 := by dsimp only [m]; ring
    rw [heq]
    exact properDivisors_covers_fresh_jump hp5 (by omega) hcop5 (by omega) hc4_def hMlt hMgap
      h3c4 (by omega) hp5_1 hp5_2 hp5_or hcov_c4
  have hp4_le_4c3 : p4 ≤ 4 * c3 := by
    have := deficient_sum_divisors hc3_def; omega
  have hdense_c4 := dense_prime_pow_step (c := c3) (p := p4) (e := e4) (R0 := 4)
    (by omega) (by decide) hp4 hp4_le_4c3 hdense_c3
  have hp5_le_5c4 : p5 ≤ 5 * c4 := by
    have hdef4 := deficient_sum_divisors hc4_def
    have hsum4 := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := c4)
    dsimp only [c4, c3] at hdef4 hsum4 ⊢
    omega
  have hdense_m := dense_prime_pow_step (c := c4) (p := p5) (e := e5) (R0 := 5)
    (by omega) (by decide) hp5 hp5_le_5c4 hdense_c4
  have hcop6 : m.Coprime p6 :=
    (((((coprime_of_lt_prime (by decide) hp6 (by omega)).pow_left _).mul_left
      ((coprime_of_lt_prime (by decide) hp6 (by omega)).pow_left _)).mul_left
      ((coprime_of_lt_prime hp3 hp6 (by omega)).pow_left _)).mul_left
      ((coprime_of_lt_prime hp4 hp6 (by omega)).pow_left _)).mul_left
      ((coprime_of_lt_prime hp5 hp6 h56).pow_left _)
  have hnm : n = m * p6 ^ e6 := hn
  rw [hnm] at ha hdeltaM ⊢
  exact pseudoperfect_of_bridge_H2 (by omega) hA1 hMlt hp6 hp6_19 hcop6 he6 hd3_m
    ha hm_def hdef_prev hcov_m hdense_m hdeltaM

/- Common Part B c4-base tail: given c4 coverage & density (<= 4), scale c4 -> m -> n.Pseudoperfect -/
set_option maxHeartbeats 800000 in
private lemma solve_from_c4_partB {n p3 p4 p5 p6 e1 e2 e3 e4 e5 e6 A : ℕ} {M : List ℕ}
    (hn21 : n < 10 ^ 21) (ha : n.Abundant) (hdef : ∀ d ∈ n.properDivisors, d.Deficient)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (he1 : 2 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hp3_in : p3 ∈ [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53])
    (hn : n = 3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6)
    (hA1 : 1 ≤ A) (hA68 : A ≤ 68)
    (hMlt : ∀ x ∈ M, x < A)
    (hMgap : ∀ t ∈ M, 2 ≤ t ∧ t - 1 ∉ M ∧ t - 2 ∉ M)
    (hcov_c4 : ∀ k, k ≤ (∑ d ∈ (3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4).properDivisors, d) - A → k ∉ M →
      IsSubsetSum (3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4).properDivisors k)
    (hdense_c4 : ∀ x, 1 ≤ x → x ≤ 3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 →
      ∃ d, d ∣ 3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 ∧ d ≤ x ∧ x ≤ 4 * d)
    (hd3_m : 3 ≤ 2 * (3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) -
      ∑ d ∈ (3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5).divisors, d)
    (hdeltaM : (∑ d ∈ n.divisors, d) - 2 * n ∉ M) :
    n.Pseudoperfect := by
  set c3 := 3 ^ e1 * 5 ^ e2 * p3 ^ e3
  set c4 := c3 * p4 ^ e4
  set m := c4 * p5 ^ e5
  have hp3_11 : 11 ≤ p3 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp3_in
    rcases hp3_in with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hp4_13 : 13 ≤ p4 := next_prime_ge 12 13 hp4 (by omega) (by decide)
  have hp5_17 : 17 ≤ p5 := next_prime_ge 14 17 hp5 (by omega) (by decide)
  have hp6_19 : 19 ≤ p6 := next_prime_ge 18 19 hp6 (by omega) (by decide)
  have hc3_ge : 495 ≤ c3 := by
    have h1 : 9 ≤ 3 ^ e1 := by calc 9 = 3 ^ 2 := by decide
      _ ≤ 3 ^ e1 := Nat.pow_le_pow_right (by decide) he1
    have h2 : 5 ≤ 5 ^ e2 := le_self_pow₀ (by decide) (by omega)
    have h3 : 11 ≤ p3 ^ e3 := le_trans hp3_11 (le_self_pow₀ hp3.pos (by omega))
    have : 9 * 5 * 11 ≤ c3 := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    omega
  have hc4_ge : 6435 ≤ c4 := by
    have h4 : 13 ≤ p4 ^ e4 := le_trans hp4_13 (le_self_pow₀ hp4.pos (by omega))
    have : 495 * 13 ≤ c4 := Nat.mul_le_mul hc3_ge h4
    omega
  have hm_ge : 109395 ≤ m := by
    have h5 : 17 ≤ p5 ^ e5 := le_trans hp5_17 (le_self_pow₀ hp5.pos (by omega))
    have : 6435 * 17 ≤ m := Nat.mul_le_mul hc4_ge h5
    omega
  have hc3_def : c3.Deficient := proper_divisor_deficient hdef
    (by rw [hn]; exact ⟨p4 ^ e4 * p5 ^ e5 * p6 ^ e6, by dsimp only [c3]; ring⟩)
    (by rw [hn]
        have h1 : 1 < p4 ^ e4 * p5 ^ e5 * p6 ^ e6 :=
          Nat.one_lt_mul_iff.mpr ⟨Nat.mul_pos (pow_pos hp4.pos _) (pow_pos hp5.pos _), pow_pos hp6.pos _,
            Or.inr (one_lt_pow₀ hp6.one_lt (by omega))⟩
        have heq : c3 * (p4 ^ e4 * p5 ^ e5 * p6 ^ e6) = 3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 := by
          dsimp only [c3]; ring
        rw [← heq]; exact lt_mul_of_one_lt_right (by omega) h1)
  have hc4_def : c4.Deficient := proper_divisor_deficient hdef
    (by rw [hn]; exact ⟨p5 ^ e5 * p6 ^ e6, by dsimp only [c4, c3]; ring⟩)
    (by rw [hn]; have h1 : 1 < p5 ^ e5 * p6 ^ e6 := Nat.one_lt_mul_iff.mpr ⟨pow_pos hp5.pos _, pow_pos hp6.pos _,
          Or.inl (one_lt_pow₀ hp5.one_lt (by omega))⟩
        have heq : c4 * (p5 ^ e5 * p6 ^ e6) = 3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 := by
          dsimp only [c4, c3]; ring
        rw [← heq]; exact lt_mul_of_one_lt_right (by omega) h1)
  have hm_def : m.Deficient := proper_divisor_deficient hdef
    (by rw [hn]; exact ⟨p6 ^ e6, rfl⟩)
    (by rw [hn]; exact lt_mul_of_one_lt_right (by omega) (one_lt_pow₀ hp6.one_lt (by omega)))
  have hdef_prev : (m * p6 ^ (e6 - 1)).Deficient := proper_divisor_deficient hdef
    (by rw [hn]
        have h1 : p6 ^ e6 = p6 ^ (e6 - 1) * p6 := by
          cases e6 with | zero => omega | succ j => simp [pow_succ]
        exact ⟨p6, by dsimp only [m, c4, c3]; rw [h1]; ring⟩)
    (by rw [hn]
        have h1 : p6 ^ e6 = p6 ^ (e6 - 1) * p6 := by
          cases e6 with | zero => omega | succ j => simp [pow_succ]
        have heq : 3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 = (m * p6 ^ (e6 - 1)) * p6 := by
          dsimp only [m, c4, c3]; rw [h1]; ring
        rw [heq]; exact lt_mul_of_one_lt_right (Nat.mul_pos (by omega) (pow_pos hp6.pos _)) hp6.one_lt)
  have h3c4 : 3 * c4 ≤ 2 * ∑ d ∈ c4.divisors, d := by
    have hsig : ∑ d ∈ c4.divisors, d = powerSum 3 e1 * powerSum 5 e2 * powerSum p3 e3 * powerSum p4 e4 :=
      sigma_eq_prod_four (by decide) (by decide) hp3 hp4 (by decide) (by omega) h34 rfl
    have h1 : 13 * 3 ^ e1 ≤ 9 * powerSum 3 e1 := by
      have := powerSum_ratio_mono (p := 3) he1
      rw [show powerSum 3 2 = 13 by decide, show (3 : ℕ) ^ 2 = 9 by decide] at this; linarith
    have h2 : 6 * 5 ^ e2 ≤ 5 * powerSum 5 e2 := by
      have := powerSum_ratio_mono (p := 5) he2
      rw [show powerSum 5 1 = 6 by decide, pow_one] at this; linarith
    have h3 : p3 ^ e3 ≤ powerSum p3 e3 := by
      cases e3 with | zero => omega | succ j => simp only [powerSum]; omega
    have h4 : p4 ^ e4 ≤ powerSum p4 e4 := by
      cases e4 with | zero => omega | succ j => simp only [powerSum]; omega
    have hprod' : 78 * (3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4) ≤
        45 * (powerSum 3 e1 * powerSum 5 e2 * powerSum p3 e3 * powerSum p4 e4) := by
      calc 78 * (3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4) = (13 * 3 ^ e1) * (6 * 5 ^ e2) * p3 ^ e3 * p4 ^ e4 := by ring
        _ ≤ (9 * powerSum 3 e1) * (5 * powerSum 5 e2) * powerSum p3 e3 * powerSum p4 e4 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
        _ = 45 * (powerSum 3 e1 * powerSum 5 e2 * powerSum p3 e3 * powerSum p4 e4) := by ring
    rw [hsig]; dsimp only [c4, c3]; omega
  have hsp4_ge : 3000 ≤ ∑ d ∈ c4.properDivisors, d := by
    have := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := c4); omega
  obtain ⟨hp5_1, hp5_2, hp5_or⟩ := p5_fresh_jump_bound hn21 ha hp3 hp4 hp5 hp6 h34 h45 h56
    he1 he2 he3 he4 he5 he6 hp3_in hA68 hn hc3_def hc4_def (by dsimp only [c4, c3] at hc4_ge; omega) hsp4_ge
  have hcop5 : p5.Coprime c4 :=
    ((((coprime_of_lt_prime (by decide) hp5 (by omega)).symm.pow_right _).mul_right
      ((coprime_of_lt_prime (by decide) hp5 (by omega)).symm.pow_right _)).mul_right
      ((coprime_of_lt_prime hp3 hp5 (by omega)).symm.pow_right _)).mul_right
      ((coprime_of_lt_prime hp4 hp5 h45).symm.pow_right _)
  have hcov_m : ∀ k, k ≤ (∑ d ∈ m.properDivisors, d) - A → k ∉ M → IsSubsetSum m.properDivisors k := by
    have heq : m = p5 ^ e5 * c4 := by dsimp only [m]; ring
    rw [heq]
    exact properDivisors_covers_fresh_jump hp5 (by omega) hcop5 (by omega) hc4_def hMlt hMgap
      h3c4 (by omega) hp5_1 hp5_2 hp5_or hcov_c4
  have hp5_le_4c4 : p5 ≤ 4 * c4 := by
    have hdef4 := deficient_sum_divisors hc4_def
    have hsum4 := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := c4)
    dsimp only [c4, c3] at hdef4 hsum4 ⊢
    omega
  have hdense_m5 := dense_prime_pow_step (c := c4) (p := p5) (e := e5) (R0 := 4)
    (by omega) (by decide) hp5 hp5_le_4c4 hdense_c4
  have hdense_m : ∀ x, 1 ≤ x → x ≤ m → ∃ d, d ∣ m ∧ d ≤ x ∧ x ≤ 6 * d := fun x hx1 hxm => by
    obtain ⟨d, hd, h1, h2⟩ := hdense_m5 x hx1 hxm
    exact ⟨d, hd, h1, by omega⟩
  have hcop6 : m.Coprime p6 :=
    (((((coprime_of_lt_prime (by decide) hp6 (by omega)).pow_left _).mul_left
      ((coprime_of_lt_prime (by decide) hp6 (by omega)).pow_left _)).mul_left
      ((coprime_of_lt_prime hp3 hp6 (by omega)).pow_left _)).mul_left
      ((coprime_of_lt_prime hp4 hp6 (by omega)).pow_left _)).mul_left
      ((coprime_of_lt_prime hp5 hp6 h56).pow_left _)
  have hnm : n = m * p6 ^ e6 := hn
  rw [hnm] at ha hdeltaM ⊢
  exact pseudoperfect_of_bridge_H2 (by omega) hA1 hMlt hp6 hp6_19 hcop6 he6 hd3_m
    ha hm_def hdef_prev hcov_m hdense_m hdeltaM

/- Part A: p3 = 7 -/
set_option maxHeartbeats 800000 in
private lemma solve_partA {n p4 p5 p6 e1 e2 e3 e4 e5 e6 : ℕ}
    (ha : n.Abundant) (hdef : ∀ d ∈ n.properDivisors, d.Deficient)
    (h7cond : 7 ∣ n → e1 = 2 ∧ ¬ 11 ∣ n)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h74 : 7 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hn : n = 3 ^ e1 * 5 ^ e2 * 7 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) :
    n.Pseudoperfect := by
  have h7n : 7 ∣ n := by
    rw [hn]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self 7 (by omega)) _) _) _) _
  have he1_2 : e1 = 2 := (h7cond h7n).1
  subst he1_2
  have he2_1 : e2 = 1 := by
    by_contra hne
    have h2 : 2 ≤ e2 := by omega
    have h1575_dvd : 1575 ∣ n := by
      rw [hn]
      have h5 : 25 ∣ 5 ^ e2 := by
        have : 5 ^ e2 = 5 ^ 2 * 5 ^ (e2 - 2) := by rw [← pow_add, Nat.add_sub_of_le h2]
        exact ⟨5 ^ (e2 - 2), by rw [this]; norm_num⟩
      have h7 : 7 ∣ 7 ^ e3 := dvd_pow_self 7 (by omega)
      have h315 : 9 * 25 * 7 ∣ 3 ^ 2 * 5 ^ e2 * 7 ^ e3 :=
        Nat.mul_dvd_mul (Nat.mul_dvd_mul dvd_rfl h5) h7
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h315 _) _) _
    have h1575_lt : 1575 < n := by
      have hpos : 0 < 3 ^ 2 * 5 ^ e2 * 7 ^ e3 := by positivity
      have htail : 1 < p4 ^ e4 * p5 ^ e5 * p6 ^ e6 :=
        Nat.one_lt_mul_iff.mpr ⟨Nat.mul_pos (pow_pos hp4.pos _) (pow_pos hp5.pos _), pow_pos hp6.pos _,
          Or.inr (one_lt_pow₀ hp6.one_lt (by omega))⟩
      have h1575_le : 1575 ≤ 3 ^ 2 * 5 ^ e2 * 7 ^ e3 :=
        Nat.le_of_dvd hpos (by
          have h5 : 25 ∣ 5 ^ e2 := by
            have : 5 ^ e2 = 5 ^ 2 * 5 ^ (e2 - 2) := by rw [← pow_add, Nat.add_sub_of_le h2]
            exact ⟨5 ^ (e2 - 2), by rw [this]; norm_num⟩
          exact Nat.mul_dvd_mul (Nat.mul_dvd_mul dvd_rfl h5) (dvd_pow_self 7 (by omega)))
      have : 3 ^ 2 * 5 ^ e2 * 7 ^ e3 < n := by
        rw [hn, show 3 ^ 2 * 5 ^ e2 * 7 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 =
          (3 ^ 2 * 5 ^ e2 * 7 ^ e3) * (p4 ^ e4 * p5 ^ e5 * p6 ^ e6) by ring]
        exact lt_mul_of_one_lt_right hpos htail
      omega
    have hdef1575 : (1575 : ℕ).Deficient := proper_divisor_deficient hdef h1575_dvd h1575_lt
    have hsig1575 : ∑ d ∈ (1575 : ℕ).divisors, d = 3224 := by
      rw [sigma_eq_prod_three (c := 1575) (p1 := 3) (e1 := 2) (p2 := 5) (e2 := 2) (p3 := 7) (e3 := 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)]
      norm_num [powerSum]
    have := deficient_sum_divisors hdef1575
    omega
  subst he2_1
  have he3_1 : e3 = 1 := by
    by_contra hne
    have h2 : 2 ≤ e3 := by omega
    have h2205_dvd : 2205 ∣ n := by
      rw [hn]
      have h7 : 49 ∣ 7 ^ e3 := by
        have : 7 ^ e3 = 7 ^ 2 * 7 ^ (e3 - 2) := by rw [← pow_add, Nat.add_sub_of_le h2]
        exact ⟨7 ^ (e3 - 2), by rw [this]; norm_num⟩
      have h315 : 9 * 5 * 49 ∣ 3 ^ 2 * 5 ^ 1 * 7 ^ e3 :=
        Nat.mul_dvd_mul (Nat.mul_dvd_mul dvd_rfl dvd_rfl) h7
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h315 _) _) _
    have h2205_lt : 2205 < n := by
      have hpos : 0 < 3 ^ 2 * 5 ^ 1 * 7 ^ e3 := by positivity
      have htail : 1 < p4 ^ e4 * p5 ^ e5 * p6 ^ e6 :=
        Nat.one_lt_mul_iff.mpr ⟨Nat.mul_pos (pow_pos hp4.pos _) (pow_pos hp5.pos _), pow_pos hp6.pos _,
          Or.inr (one_lt_pow₀ hp6.one_lt (by omega))⟩
      have h2205_le : 2205 ≤ 3 ^ 2 * 5 ^ 1 * 7 ^ e3 :=
        Nat.le_of_dvd hpos (by
          have h7 : 49 ∣ 7 ^ e3 := by
            have : 7 ^ e3 = 7 ^ 2 * 7 ^ (e3 - 2) := by rw [← pow_add, Nat.add_sub_of_le h2]
            exact ⟨7 ^ (e3 - 2), by rw [this]; norm_num⟩
          exact Nat.mul_dvd_mul (Nat.mul_dvd_mul dvd_rfl dvd_rfl) h7)
      have : 3 ^ 2 * 5 ^ 1 * 7 ^ e3 < n := by
        rw [hn, show 3 ^ 2 * 5 ^ 1 * 7 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 =
          (3 ^ 2 * 5 ^ 1 * 7 ^ e3) * (p4 ^ e4 * p5 ^ e5 * p6 ^ e6) by ring]
        exact lt_mul_of_one_lt_right hpos htail
      omega
    have hdef2205 : (2205 : ℕ).Deficient := proper_divisor_deficient hdef h2205_dvd h2205_lt
    have hsig2205 : ∑ d ∈ (2205 : ℕ).divisors, d = 4446 := by
      rw [sigma_eq_prod_three (c := 2205) (p1 := 3) (e1 := 2) (p2 := 5) (e2 := 1) (p3 := 7) (e3 := 2)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)]
      norm_num [powerSum]
    have := deficient_sum_divisors hdef2205
    omega
  subst he3_1
  -- Now n = 315 * p4^e4 * p5^e5 * p6^e6!
  have hn315 : n = 315 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 := by rw [hn]; ring
  have hsig315 : ∑ d ∈ (315 : ℕ).divisors, d = 624 := by
    rw [sigma_eq_prod_three (c := 315) (p1 := 3) (e1 := 2) (p2 := 5) (e2 := 1) (p3 := 7) (e3 := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    decide
  have hsp315 : ∑ d ∈ (315 : ℕ).properDivisors, d = 309 := by
    have := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := 315); omega
  have hcop315_p4 : (315 : ℕ).Coprime p4 := by
    have h1 : (3 : ℕ).Coprime p4 := coprime_of_lt_prime (by decide) hp4 (by omega)
    have h2 : (5 : ℕ).Coprime p4 := coprime_of_lt_prime (by decide) hp4 (by omega)
    have h3 : (7 : ℕ).Coprime p4 := coprime_of_lt_prime (by decide) hp4 h74
    rw [show (315 : ℕ) = 3 ^ 2 * 5 * 7 by decide]
    exact ((h1.pow_left 2).mul_left h2).mul_left h3
  have hp4_107 : 107 ≤ p4 := by
    have hdvd : 315 * p4 ∣ n := by
      rw [hn315]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.mul_dvd_mul_left 315 (dvd_pow_self p4 (by omega))) _) _
    have hlt : 315 * p4 < n := by
      rw [hn315]
      have h1 : p4 ≤ p4 ^ e4 := le_self_pow₀ hp4.pos (by omega)
      have h2 : 1 < p5 ^ e5 * p6 ^ e6 := Nat.one_lt_mul_iff.mpr ⟨pow_pos hp5.pos _, pow_pos hp6.pos _,
        Or.inl (one_lt_pow₀ hp5.one_lt (by omega))⟩
      have : 315 * p4 * (p5 ^ e5 * p6 ^ e6) ≤ 315 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 := by
        have := Nat.mul_le_mul_right (p5 ^ e5 * p6 ^ e6) (Nat.mul_le_mul_left 315 h1)
        linarith
      have := lt_mul_of_one_lt_right (Nat.mul_pos (by decide : 0 < 315) hp4.pos) h2
      omega
    have hdef_315p4 := deficient_sum_divisors (proper_divisor_deficient hdef hdvd hlt)
    rw [hcop315_p4.sum_divisors_mul, hsig315, hp4.divisors, Finset.sum_pair hp4.ne_one.symm] at hdef_315p4
    exact next_prime_ge 105 107 hp4 (by omega) (by decide)
  have hp5_step : p4 + 2 ≤ p5 := odd_prime_step hp4 hp5 (by omega) h45
  have hp6_step : p5 + 2 ≤ p6 := odd_prime_step hp5 hp6 (by omega) h56
  have hcop315_tail : (315 : ℕ).Coprime (p4 ^ e4 * p5 ^ e5 * p6 ^ e6) := by
    have hf : ∀ q e, q.Prime → 7 < q → (315 : ℕ).Coprime (q ^ e) := fun q e hq hlt => by
      rw [show (315 : ℕ) = 3 ^ 2 * 5 * 7 by decide]
      exact ((((coprime_of_lt_prime (by decide) hq (by omega)).pow_left 2).mul_left
        (coprime_of_lt_prime (by decide) hq (by omega))).mul_left
        (coprime_of_lt_prime (by decide) hq hlt)).pow_right e
    exact ((hf p4 e4 hp4 h74).mul_right (hf p5 e5 hp5 (by omega))).mul_right (hf p6 e6 hp6 (by omega))
  have hp4_le311 : p4 ≤ 311 := by
    by_contra! hgt311
    have h313 : 313 ≤ p4 := next_prime_ge 312 313 hp4 (by omega) (fun k h1 h2 => by interval_cases k; norm_num)
    have hbd := ceil_bound_c3_tail ha hp4 hp5 hp6 h45 h56 hcop315_tail hsig315
      (by rw [hn315]; ring) (by decide : 2 ≤ 313) h313
      (by decide : 2 ≤ 315) (by omega) (by decide : 2 ≤ 317) (by omega)
    omega
  set c4 := 315 * p4 ^ e4
  set m := c4 * p5 ^ e5
  have hc4_def : c4.Deficient := proper_divisor_deficient hdef
    (by rw [hn315]; exact ⟨p5 ^ e5 * p6 ^ e6, by dsimp only [c4]; ring⟩)
    (by rw [hn315]; have h1 : 1 < p5 ^ e5 * p6 ^ e6 := Nat.one_lt_mul_iff.mpr ⟨pow_pos hp5.pos _, pow_pos hp6.pos _,
          Or.inl (one_lt_pow₀ hp5.one_lt (by omega))⟩
        have heq : c4 * (p5 ^ e5 * p6 ^ e6) = 315 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 := by dsimp only [c4]; ring
        rw [← heq]; exact lt_mul_of_one_lt_right (Nat.mul_pos (by decide : 0 < 315) (pow_pos hp4.pos _)) h1)
  have hm_def : m.Deficient := proper_divisor_deficient hdef
    (by rw [hn315]; exact ⟨p6 ^ e6, rfl⟩)
    (by rw [hn315]
        have hm_pos : 0 < m := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 315) (pow_pos hp4.pos _)) (pow_pos hp5.pos _)
        exact lt_mul_of_one_lt_right hm_pos (one_lt_pow₀ hp6.one_lt (by omega)))
  have hdef_prev : (m * p6 ^ (e6 - 1)).Deficient := proper_divisor_deficient hdef
    (by rw [hn315]
        have h1 : p6 ^ e6 = p6 ^ (e6 - 1) * p6 := by
          cases e6 with | zero => omega | succ j => simp [pow_succ]
        exact ⟨p6, by dsimp only [m, c4]; rw [h1]; ring⟩)
    (by rw [hn315]
        have h1 : p6 ^ e6 = p6 ^ (e6 - 1) * p6 := by
          cases e6 with | zero => omega | succ j => simp [pow_succ]
        have heq : 315 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 = (m * p6 ^ (e6 - 1)) * p6 := by
          dsimp only [m, c4]; rw [h1]; ring
        rw [heq]; exact lt_mul_of_one_lt_right (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 315) (pow_pos hp4.pos _))
          (pow_pos hp5.pos _)) (pow_pos hp6.pos _)) hp6.one_lt)
  -- Divisibility by 6: 6 | sigma(315) = 624, so 6 | sigma(c4), 6 | sigma(m), 3 | delta!
  have h6_s4 : 6 ∣ ∑ d ∈ c4.divisors, d := by
    have hsig : ∑ d ∈ c4.divisors, d = 624 * powerSum p4 e4 := by
      dsimp only [c4]; rw [(hcop315_p4.pow_right e4).sum_divisors_mul, hsig315, powerSum_eq_sigma hp4]
    rw [hsig]; exact ⟨104 * powerSum p4 e4, by ring⟩
  have hcop315_q : ∀ q, q.Prime → 7 < q → (315 : ℕ).Coprime q := fun q hq hlt => by
    rw [show (315 : ℕ) = 3 ^ 2 * 5 * 7 by decide]
    exact (((coprime_of_lt_prime (by decide : Nat.Prime 3) hq (by omega)).pow_left 2).mul_left
      (coprime_of_lt_prime (by decide : Nat.Prime 5) hq (by omega))).mul_left
      (coprime_of_lt_prime (by decide : Nat.Prime 7) hq hlt)
  have h6_sm : 6 ∣ ∑ d ∈ m.divisors, d := by
    have hcop5 : c4.Coprime (p5 ^ e5) :=
      ((hcop315_q p5 hp5 (by omega)).mul_left ((coprime_of_lt_prime hp4 hp5 h45).pow_left e4)).pow_right e5
    have hsig : ∑ d ∈ m.divisors, d = (∑ d ∈ c4.divisors, d) * powerSum p5 e5 := by
      dsimp only [m]; rw [hcop5.sum_divisors_mul, powerSum_eq_sigma hp5]
    rw [hsig]; exact dvd_mul_of_dvd_left h6_s4 _
  have h3_c4 : 3 ∣ c4 := by dsimp only [c4]; exact ⟨105 * p4 ^ e4, by ring⟩
  have h3_m : 3 ∣ m := dvd_mul_of_dvd_left h3_c4 _
  have h3_n : 3 ∣ n := by rw [hn315]; exact dvd_mul_of_dvd_left h3_m _
  have hd4_ge6 : 6 ≤ 2 * c4 - ∑ d ∈ c4.divisors, d := by
    have hlt := deficient_sum_divisors hc4_def
    obtain ⟨a, ha'⟩ := h3_c4; obtain ⟨b, hb'⟩ := h6_s4; omega
  have hdm_ge6 : 6 ≤ 2 * m - ∑ d ∈ m.divisors, d := by
    have hlt := deficient_sum_divisors hm_def
    obtain ⟨a, ha'⟩ := h3_m; obtain ⟨b, hb'⟩ := h6_sm; omega
  have h3_delta : 3 ∣ (∑ d ∈ n.divisors, d) - 2 * n := by
    have hcop6 : m.Coprime (p6 ^ e6) :=
      (((hcop315_q p6 hp6 (by omega)).mul_left
        ((coprime_of_lt_prime hp4 hp6 (by omega)).pow_left e4)).mul_left
        ((coprime_of_lt_prime hp5 hp6 h56).pow_left e5)).pow_right e6
    have hsig : ∑ d ∈ n.divisors, d = (∑ d ∈ m.divisors, d) * powerSum p6 e6 := by
      rw [hn315, show 315 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 = m * p6 ^ e6 from rfl,
        hcop6.sum_divisors_mul, powerSum_eq_sigma hp6]
    have h3_sn : 3 ∣ ∑ d ∈ n.divisors, d := by
      rw [hsig]; exact dvd_mul_of_dvd_left (dvd_trans (by decide : 3 ∣ 6) h6_sm) _
    exact Nat.dvd_sub h3_sn (dvd_mul_of_dvd_right h3_n 2)
  have hcop6 : m.Coprime p6 :=
    ((hcop315_q p6 hp6 (by omega)).mul_left
      ((coprime_of_lt_prime hp4 hp6 (by omega)).pow_left e4)).mul_left
      ((coprime_of_lt_prime hp5 hp6 h56).pow_left e5)
  have hcop5 : p5.Coprime c4 :=
    (hcop315_q p5 hp5 (by omega)).symm.mul_right ((coprime_of_lt_prime hp4 hp5 h45).symm.pow_right e4)
  -- From d4 >= 6 and n abundant, 6*p5 < 4*c4 (so p5 <= (2/3)*c4)!
  have hp5_le_c4 : 3 * p5 < 2 * c4 := by
    have hcop_t : c4.Coprime (p5 ^ e5 * p6 ^ e6) :=
      (hcop5.symm.pow_right e5).mul_right
        (((hcop315_q p6 hp6 (by omega)).mul_left
          ((coprime_of_lt_prime hp4 hp6 (by omega)).pow_left e4)).pow_right e6)
    have hceil := ceil_bound_c4_tail ha hp5 hp6 h56 hcop_t rfl (by rw [hn315]; dsimp only [c4]; ring)
      hp5.two_le le_rfl (by omega : 2 ≤ p5 + 2) hp6_step
    rw [show p5 + 2 - 1 = p5 + 1 by omega] at hceil
    set s4 := ∑ d ∈ c4.divisors, d
    set d4 := 2 * c4 - s4
    have hsm : s4 + d4 = 2 * c4 := by have := deficient_sum_divisors hc4_def; omega
    have hp5_sub : (p5 - 1) + 1 = p5 := by omega
    have hp5_sq : (p5 - 1) * (p5 + 1) + 1 = p5 * p5 := by nlinarith only [hp5_sub]
    have ha1 : 2 * c4 * (p5 - 1) * (p5 + 1) + 2 * c4 = 2 * c4 * (p5 * p5) := by
      calc 2 * c4 * (p5 - 1) * (p5 + 1) + 2 * c4 = 2 * c4 * ((p5 - 1) * (p5 + 1) + 1) := by ring
        _ = 2 * c4 * (p5 * p5) := by rw [hp5_sq]
    have ha3 : (s4 + d4) * (p5 * (p5 + 2)) = 2 * c4 * (p5 * p5) + 4 * c4 * p5 := by rw [hsm]; ring
    have ha4 : (s4 + d4) * (p5 * (p5 + 2)) = s4 * (p5 * (p5 + 2)) + d4 * (p5 * (p5 + 2)) := by ring
    have hstep : d4 * (p5 * (p5 + 2)) < 4 * c4 * p5 + 2 * c4 := by
      have : s4 * p5 * (p5 + 2) = s4 * (p5 * (p5 + 2)) := by ring
      omega
    by_contra! hge
    have h1 : 6 * (p5 * (p5 + 2)) ≤ d4 * (p5 * (p5 + 2)) := Nat.mul_le_mul_right _ hd4_ge6
    nlinarith only [hstep, h1, hge, hp4_107, hp5_step]
  have h3c4 : 3 * c4 ≤ 2 * ∑ d ∈ c4.divisors, d := by
    have hsig : ∑ d ∈ c4.divisors, d = 624 * powerSum p4 e4 := by
      dsimp only [c4]; rw [(hcop315_p4.pow_right e4).sum_divisors_mul, hsig315, powerSum_eq_sigma hp4]
    have h4 : p4 ^ e4 ≤ powerSum p4 e4 := by
      cases e4 with | zero => omega | succ j => simp only [powerSum]; omega
    rw [hsig]; dsimp only [c4]; nlinarith
  have hc4_ge : 33705 ≤ c4 := by
    have : 107 ≤ p4 ^ e4 := le_trans hp4_107 (le_self_pow₀ hp4.pos (by omega))
    dsimp only [c4]; omega
  have hm_ge : 3673845 ≤ m := by
    have : 109 ≤ p5 ^ e5 := le_trans (by omega : 109 ≤ p5) (le_self_pow₀ hp5.pos (by omega))
    dsimp only [m]; nlinarith
  have hsp4_ge : 315 * p4 ^ e4 * 98 / 100 ≤ ∑ d ∈ c4.properDivisors, d := by
    have hsig : ∑ d ∈ c4.divisors, d = 624 * powerSum p4 e4 := by
      dsimp only [c4]; rw [(hcop315_p4.pow_right e4).sum_divisors_mul, hsig315, powerSum_eq_sigma hp4]
    have h4 : p4 ^ e4 ≤ powerSum p4 e4 := by
      cases e4 with | zero => omega | succ j => simp only [powerSum]; omega
    have hS4 := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := c4)
    have : 624 * p4 ^ e4 ≤ ∑ d ∈ c4.divisors, d := by rw [hsig]; exact Nat.mul_le_mul_left 624 h4
    have h309 : 309 * p4 ^ e4 ≤ ∑ d ∈ c4.properDivisors, d := by dsimp only [c4] at this hS4 ⊢; omega
    have h98 : 315 * p4 ^ e4 * 98 ≤ 309 * p4 ^ e4 * 100 := by omega
    omega
  by_cases hp4_293 : p4 ≤ 293
  · -- Subcase A1: 107 <= p4 <= 293, base 315 (A = 3, M = [2])
    have hcard315 : (315 : ℕ).divisors.card = 12 :=
      card_divisors_of_three (b := 315) (p1 := 3) (e1 := 2) (p2 := 5) (e2 := 1) (p3 := 7) (e3 := 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨hA1, hMlt, hdense315, hcov315⟩ := checkBaseDivList_sound (by decide) hcard315 base_315
    have hdef315 : (315 : ℕ).Deficient := by
      change ∑ d ∈ (315 : ℕ).properDivisors, d < 315; omega
    have hcov_c4 : ∀ k, k ≤ (∑ d ∈ c4.properDivisors, d) - 3 → k ∉ ([2] : List ℕ) →
        IsSubsetSum c4.properDivisors k := by
      have heq : c4 = p4 ^ e4 * 315 := by dsimp only [c4]; ring
      rw [heq]
      exact properDivisors_covers_fresh_jump hp4 (by omega) hcop315_p4.symm (by decide) hdef315
        hMlt (by decide) (by rw [hsig315]; decide) (by rw [hsp315]; decide)
        (by rw [hsp315]; omega) (by rw [hsig315]; omega) (Or.inr (by rw [hsig315]; omega)) hcov315
    have hS4 := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := c4)
    have hsp4_big : 30000 ≤ ∑ d ∈ c4.properDivisors, d := by omega
    have hp5_1 : p5 ≤ (∑ d ∈ c4.properDivisors, d) - 2 * 3 + 1 := by omega
    have hp5_2 : 2 * p5 ≤ (∑ d ∈ c4.divisors, d) - 2 * 3 + 1 := by omega
    have hp5_or : 2 * p5 ≤ (∑ d ∈ c4.properDivisors, d) - 2 * 3 + 1 ∨
        (2 * c4 - ∑ d ∈ c4.divisors, d) + 2 * 3 ≤ p5 + 1 := by
      by_cases h2p : 2 * p5 ≤ (∑ d ∈ c4.properDivisors, d) - 2 * 3 + 1
      · exact Or.inl h2p
      · right
        have hcop_t : c4.Coprime (p5 ^ e5 * p6 ^ e6) :=
          (hcop5.symm.pow_right e5).mul_right
            (((hcop315_q p6 hp6 (by omega)).mul_left
              ((coprime_of_lt_prime hp4 hp6 (by omega)).pow_left e4)).pow_right e6)
        have hceil := ceil_bound_c4_tail ha hp5 hp6 h56 hcop_t rfl (by rw [hn315]; dsimp only [c4]; ring)
          hp5.two_le le_rfl (by omega : 2 ≤ p5 + 2) hp6_step
        rw [show p5 + 2 - 1 = p5 + 1 by omega] at hceil
        set s4 := ∑ d ∈ c4.divisors, d
        set d4 := 2 * c4 - s4
        have hsm : s4 + d4 = 2 * c4 := by have := deficient_sum_divisors hc4_def; omega
        have hp5_sub : (p5 - 1) + 1 = p5 := by omega
        have hp5_sq : (p5 - 1) * (p5 + 1) + 1 = p5 * p5 := by nlinarith only [hp5_sub]
        have ha1 : 2 * c4 * (p5 - 1) * (p5 + 1) + 2 * c4 = 2 * c4 * (p5 * p5) := by
          calc 2 * c4 * (p5 - 1) * (p5 + 1) + 2 * c4 = 2 * c4 * ((p5 - 1) * (p5 + 1) + 1) := by ring
            _ = 2 * c4 * (p5 * p5) := by rw [hp5_sq]
        have ha3 : (s4 + d4) * (p5 * (p5 + 2)) = 2 * c4 * (p5 * p5) + 4 * c4 * p5 := by rw [hsm]; ring
        have ha4 : (s4 + d4) * (p5 * (p5 + 2)) = s4 * (p5 * (p5 + 2)) + d4 * (p5 * (p5 + 2)) := by ring
        have hstep : d4 * (p5 * (p5 + 2)) < 4 * c4 * p5 + 2 * c4 := by
          have : s4 * p5 * (p5 + 2) = s4 * (p5 * (p5 + 2)) := by ring
          omega
        have h5p : 2 * c4 < 5 * p5 := by omega
        have hd4_lt11 : d4 < 11 := by
          by_contra! hge
          have h1 : 11 * (p5 * (p5 + 2)) ≤ d4 * (p5 * (p5 + 2)) := Nat.mul_le_mul_right _ hge
          nlinarith only [hstep, h1, h5p, hp4_107, hp5_step]
        omega
    have hcov_m : ∀ k, k ≤ (∑ d ∈ m.properDivisors, d) - 3 → k ∉ ([2] : List ℕ) →
        IsSubsetSum m.properDivisors k := by
      have heq : m = p5 ^ e5 * c4 := by dsimp only [m]; ring
      rw [heq]
      exact properDivisors_covers_fresh_jump hp5 (by omega) hcop5 (by omega) hc4_def hMlt (by decide)
        h3c4 (by omega) hp5_1 hp5_2 hp5_or hcov_c4
    have hdense_c4 := dense_prime_pow_step (c := 315) (p := p4) (e := e4) (R0 := 3)
      (by decide) (by decide) hp4 (by omega) hdense315
    have hdense_m5 := dense_prime_pow_step (c := c4) (p := p5) (e := e5) (R0 := 4)
      (by omega) (by decide) hp5 (by omega) hdense_c4
    have hdense_m : ∀ x, 1 ≤ x → x ≤ m → ∃ d, d ∣ m ∧ d ≤ x ∧ x ≤ 6 * d := fun x hx1 hxm => by
      obtain ⟨d, hd, h1, h2⟩ := hdense_m5 x hx1 hxm; exact ⟨d, hd, h1, by omega⟩
    have hdeltaM : (∑ d ∈ n.divisors, d) - 2 * n ∉ ([2] : List ℕ) := by
      intro hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      have hmod := Nat.mod_eq_zero_of_dvd h3_delta; omega
    have hnm : n = m * p6 ^ e6 := hn315
    rw [hnm] at ha hdeltaM ⊢
    exact pseudoperfect_of_bridge_H2 (by omega) hA1 hMlt hp6 (by omega) hcop6 he6 (by omega)
      ha hm_def hdef_prev hcov_m hdense_m hdeltaM
  · -- Subcase A2: p4 in {307, 311}
    have hp4_cases : p4 = 307 ∨ p4 = 311 := by
      have : 294 ≤ p4 := by omega
      interval_cases p4
      all_goals first | (left; rfl) | (right; rfl) | (exfalso; exact absurd hp4 (by norm_num))
    rcases hp4_cases with rfl | rfl
    · -- p4 = 307: base 315 * 307 = 96705 (A = 3, M = [2]), p5 <= 313!
      have hp5_le313 : p5 ≤ 313 := by
        by_contra! hgt313
        have h317 : 317 ≤ p5 := next_prime_ge 314 317 hp5 (by omega) (fun k h1 h2 => by interval_cases k <;> norm_num)
        have hbd := ceil_bound_c3_tail ha hp4 hp5 hp6 h45 h56 hcop315_tail hsig315
          (by rw [hn315]; ring) (by decide : 2 ≤ 307) le_rfl
          (by decide : 2 ≤ 317) h317 (by decide : 2 ≤ 319) (by omega)
        omega
      have hcard : (96705 : ℕ).divisors.card = 24 :=
        card_divisors_of_four (b := 96705) (p1 := 3) (e1 := 2) (p2 := 5) (e2 := 1)
          (p3 := 7) (e3 := 1) (p4 := 307) (e4 := 1)
          (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by norm_num)
      obtain ⟨hA1, hMlt, hdense0, hcov0⟩ := checkBaseDivList_sound (by decide) hcard base_315_307
      have hsp0 : ∑ d ∈ (96705 : ℕ).properDivisors, d = 95487 := by
        rw [sp_of_four (b := 96705) (p1 := 3) (e1 := 2) (p2 := 5) (e2 := 1)
          (p3 := 7) (e3 := 1) (p4 := 307) (e4 := 1)
          (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by norm_num)]
        norm_num [powerSum]
      have hcrs := checkCRS_sound (by decide : (315 : ℕ) ≠ 0) (by decide : 0 < 307) crs_315_307
      have hcov_c4 : ∀ k, k ≤ (∑ d ∈ c4.properDivisors, d) - 3 → k ∉ ([2] : List ℕ) →
          IsSubsetSum c4.properDivisors k := by
        have heq : c4 = 307 ^ e4 * 315 := by dsimp only [c4]; ring
        have h0eq : 307 ^ 1 * 315 = 96705 := by norm_num
        rw [heq]
        exact properDivisors_covers_crs_pow (q := 307) (e0 := 1) (u := 315) (A := 3) (R := 309) (M := [2])
          (by norm_num) (by decide) le_rfl he4 (by norm_num) (by decide) hMlt
          (by rw [h0eq, hsp0]; decide) (by rw [h0eq, hsp0]; decide) hcrs (by rw [h0eq]; exact hcov0)
      have hsp4_ge0 : 95487 ≤ ∑ d ∈ c4.properDivisors, d := by
        have heq : c4 = 96705 * 307 ^ (e4 - 1) := by
          have h1 : 307 ^ e4 = 307 * 307 ^ (e4 - 1) := by
            cases e4 with | zero => omega | succ j => simp [pow_succ']
          dsimp only [c4]; rw [h1]; ring
        rw [heq, ← hsp0]
        exact sum_properDivisors_mono_mul (by decide) (Nat.one_le_pow _ _ (by decide))
      have hS4 := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := c4)
      have hcov_m : ∀ k, k ≤ (∑ d ∈ m.properDivisors, d) - 3 → k ∉ ([2] : List ℕ) →
          IsSubsetSum m.properDivisors k := by
        have heq : m = p5 ^ e5 * c4 := by dsimp only [m]; ring
        rw [heq]
        exact properDivisors_covers_fresh_jump hp5 (by omega) hcop5 (by omega) hc4_def hMlt (by decide)
          h3c4 (by omega) (by omega) (by omega) (Or.inl (by omega)) hcov_c4
      have hdense_m4 : ∀ x, 1 ≤ x → x ≤ m → ∃ d, d ∣ m ∧ d ≤ x ∧ x ≤ 4 * d := by
        have hm_eq : m = 96705 * (307 ^ (e4 - 1) * p5 ^ e5) := by
          have h1 : 307 ^ e4 = 307 * 307 ^ (e4 - 1) := by
            cases e4 with | zero => omega | succ j => simp [pow_succ']
          dsimp only [m, c4]; rw [h1]; ring
        rw [hm_eq]
        refine dense_divisors_mul_gen (by decide) (by decide)
          (Nat.mul_pos (pow_pos (by decide) _) (pow_pos hp5.pos _)) ?_ hdense0
        intro q hq
        have hq' := Nat.mem_primeFactors.mp hq
        rcases hq'.1.dvd_mul.mp hq'.2.1 with hq1 | hq2
        · have := (Nat.prime_dvd_prime_iff_eq hq'.1 (by norm_num)).mp (hq'.1.dvd_of_dvd_pow hq1); omega
        · have := (Nat.prime_dvd_prime_iff_eq hq'.1 hp5).mp (hq'.1.dvd_of_dvd_pow hq2); omega
      have hdense_m : ∀ x, 1 ≤ x → x ≤ m → ∃ d, d ∣ m ∧ d ≤ x ∧ x ≤ 6 * d := fun x hx1 hxm => by
        obtain ⟨d, hd, h1, h2⟩ := hdense_m4 x hx1 hxm; exact ⟨d, hd, h1, by omega⟩
      have hdeltaM : (∑ d ∈ n.divisors, d) - 2 * n ∉ ([2] : List ℕ) := by
        intro hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        have hmod := Nat.mod_eq_zero_of_dvd h3_delta; omega
      have hnm : n = m * p6 ^ e6 := hn315
      rw [hnm] at ha hdeltaM ⊢
      exact pseudoperfect_of_bridge_H2 (by omega) hA1 hMlt hp6 (by omega) hcop6 he6 (by omega)
        ha hm_def hdef_prev hcov_m hdense_m hdeltaM
    · -- p4 = 311: p5 = 313 is forced! Scale 315*311 -> 315*311*313^e5 via fresh_jump, THEN scale by 311^(e4-1) via CRS!
      have hp5_313 : p5 = 313 := by
        have h313 : 313 ≤ p5 := next_prime_ge 312 313 hp5 (by omega) (fun k h1 h2 => by interval_cases k; norm_num)
        by_contra hne
        have h317 : 317 ≤ p5 := next_prime_ge 314 317 hp5 (by omega) (fun k h1 h2 => by interval_cases k <;> norm_num)
        have hbd := ceil_bound_c3_tail ha hp4 hp5 hp6 h45 h56 hcop315_tail hsig315
          (by rw [hn315]; ring) (by decide : 2 ≤ 311) le_rfl
          (by decide : 2 ≤ 317) h317 (by decide : 2 ≤ 319) (by omega)
        omega
      subst hp5_313
      set M311 : List ℕ := [2, 307, 310, 313, 622, 625, 628, 1240, 1243, 1246]
      obtain ⟨hdense0, hcov0⟩ := base_315_311_cov
      have hsp0 : ∑ d ∈ (97965 : ℕ).properDivisors, d = 96723 := by
        rw [sp_of_four (b := 97965) (p1 := 3) (e1 := 2) (p2 := 5) (e2 := 1)
          (p3 := 7) (e3 := 1) (p4 := 311) (e4 := 1)
          (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by norm_num)]
        norm_num [powerSum]
      have hsig0 : ∑ d ∈ (97965 : ℕ).divisors, d = 194688 := by
        have := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := 97965); omega
      have hdef0 : (97965 : ℕ).Deficient := by
        change ∑ d ∈ (97965 : ℕ).properDivisors, d < 97965; omega
      have hMlt : ∀ x ∈ M311, x < 1247 := by decide
      have hMgap : ∀ t ∈ M311, 2 ≤ t ∧ t - 1 ∉ M311 ∧ t - 2 ∉ M311 := by decide
      -- Step 1: 97965 -> 313^e5 * 97965 via fresh_jump!
      have hcov_mid : ∀ k, k ≤ (∑ d ∈ (313 ^ e5 * 97965).properDivisors, d) - 1247 → k ∉ M311 →
          IsSubsetSum (313 ^ e5 * 97965).properDivisors k :=
        properDivisors_covers_fresh_jump (c := 97965) (q := 313) (e := e5) (A := 1247) (M := M311)
          (by norm_num) (by decide) (by norm_num) (by decide) hdef0 hMlt hMgap
          (by rw [hsig0]; decide) (by rw [hsp0]; decide)
          (by rw [hsp0]; decide) (by rw [hsig0]; decide) (Or.inl (by rw [hsp0]; decide)) hcov0
      -- Step 2: 311^1 * (315 * 313^e5) -> 311^e4 * (315 * 313^e5) = m via CRS(315, 624, 311)!
      have hsp_mid_ge : 30000000 ≤ ∑ d ∈ (311 ^ 1 * (315 * 313 ^ e5)).properDivisors, d := by
        have h1 : 311 ^ 1 * (315 * 313 ^ e5) = 30663045 * 313 ^ (e5 - 1) := by
          have hp : 313 ^ e5 = 313 * 313 ^ (e5 - 1) := by
            cases e5 with | zero => omega | succ j => simp [pow_succ']
          rw [hp]; ring
        have hsp_base : ∑ d ∈ (30663045 : ℕ).properDivisors, d = 30468987 := by
          have hsig : ∑ d ∈ (30663045 : ℕ).divisors, d = 61132032 := by
            have hcop : (97965 : ℕ).Coprime 313 := by norm_num
            have hp313 : Nat.Prime 313 := by norm_num
            rw [show (30663045 : ℕ) = 97965 * 313 by norm_num, hcop.sum_divisors_mul, hsig0,
              hp313.divisors, Finset.sum_pair (by decide)]
            norm_num
          have := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := 30663045); omega
        rw [h1]
        have := sum_properDivisors_mono_mul (m := 30663045) (K := 313 ^ (e5 - 1))
          (by decide) (Nat.one_le_pow _ _ (by decide))
        omega
      have hcrs315 := checkCRS_sound (by decide : (315 : ℕ) ≠ 0) (by decide : 0 < 311) crs_315_311
      have hcrs_u := crs_mono_dvd (u := 315) (v := 315 * 313 ^ e5) (dvd_mul_right 315 _)
        (Nat.mul_pos (by decide) (pow_pos (by decide) _)).ne' hcrs315
      have hcop311_u : (311 : ℕ).Coprime (315 * 313 ^ e5) :=
        (by norm_num : (311 : ℕ).Coprime 315).mul_right ((by norm_num : (311 : ℕ).Coprime 313).pow_right e5)
      have hcov_m : ∀ k, k ≤ (∑ d ∈ m.properDivisors, d) - 1247 → k ∉ M311 →
          IsSubsetSum m.properDivisors k := by
        have heq_m : m = 311 ^ e4 * (315 * 313 ^ e5) := by dsimp only [m, c4]; ring
        have heq_mid : 311 ^ 1 * (315 * 313 ^ e5) = 313 ^ e5 * 97965 := by ring
        rw [heq_m]
        exact properDivisors_covers_crs_pow (q := 311) (e0 := 1) (u := 315 * 313 ^ e5)
          (A := 1247) (R := 624) (M := M311)
          (by norm_num) (by decide) le_rfl he4 hcop311_u
          (by have := Nat.one_le_pow e5 313 (by decide); omega)
          hMlt (by omega) (by omega) hcrs_u (by rw [heq_mid]; exact hcov_mid)
      have hdense_m4 : ∀ x, 1 ≤ x → x ≤ m → ∃ d, d ∣ m ∧ d ≤ x ∧ x ≤ 4 * d := by
        have hm_eq : m = 97965 * (311 ^ (e4 - 1) * 313 ^ e5) := by
          have h1 : 311 ^ e4 = 311 * 311 ^ (e4 - 1) := by
            cases e4 with | zero => omega | succ j => simp [pow_succ']
          dsimp only [m, c4]; rw [h1]; ring
        rw [hm_eq]
        refine dense_divisors_mul_gen (by decide) (by decide)
          (Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _)) ?_ hdense0
        intro q hq
        have hq' := Nat.mem_primeFactors.mp hq
        rcases hq'.1.dvd_mul.mp hq'.2.1 with hq1 | hq2
        · have := (Nat.prime_dvd_prime_iff_eq hq'.1 (by norm_num)).mp (hq'.1.dvd_of_dvd_pow hq1); omega
        · have := (Nat.prime_dvd_prime_iff_eq hq'.1 (by norm_num)).mp (hq'.1.dvd_of_dvd_pow hq2); omega
      have hdense_m : ∀ x, 1 ≤ x → x ≤ m → ∃ d, d ∣ m ∧ d ≤ x ∧ x ≤ 6 * d := fun x hx1 hxm => by
        obtain ⟨d, hd, h1, h2⟩ := hdense_m4 x hx1 hxm; exact ⟨d, hd, h1, by omega⟩
      have hm_ge30m : 30663045 ≤ m := by
        have h1 : 311 ≤ 311 ^ e4 := le_self_pow₀ (by decide) (by omega)
        have h2 : 313 ≤ 313 ^ e5 := le_self_pow₀ (by decide) (by omega)
        have : 315 * 311 * 313 ≤ m := Nat.mul_le_mul (Nat.mul_le_mul_left 315 h1) h2
        omega
      have hdeltaM : (∑ d ∈ n.divisors, d) - 2 * n ∉ M311 := by
        intro hmem
        have hmod := Nat.mod_eq_zero_of_dvd h3_delta
        simp only [M311, List.mem_cons, List.not_mem_nil, or_false] at hmem
        omega
      have hnm : n = m * p6 ^ e6 := hn315
      rw [hnm] at ha hdeltaM ⊢
      exact pseudoperfect_of_bridge_H2 (by omega) (by decide) hMlt hp6 (by omega) hcop6 he6 (by omega)
        ha hm_def hdef_prev hcov_m hdense_m hdeltaM

/- Part B1: e1 >= 3, e2 >= 2, p3 in [11..53] (universal base 675 = 3^3 * 5^2) -/
set_option maxHeartbeats 800000 in
private lemma solve_B_ge3_ge2 {n p3 p4 p5 p6 e1 e2 e3 e4 e5 e6 : ℕ}
    (hn21 : n < 10 ^ 21) (ha : n.Abundant) (hdef : ∀ d ∈ n.properDivisors, d.Deficient)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (he1 : 3 ≤ e1) (he2 : 2 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hp3_in : p3 ∈ [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53])
    (hn : n = 3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6)
    (hd3_m : 3 ≤ 2 * (3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) -
      ∑ d ∈ (3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5).divisors, d)
    (hdeltaM35 : (∑ d ∈ n.divisors, d) - 2 * n ∉ M35) :
    n.Pseudoperfect := by
  set c2 := 3 ^ e1 * 5 ^ e2
  set c3 := c2 * p3 ^ e3
  have hp3_11 : 11 ≤ p3 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp3_in
    rcases hp3_in with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hp3_le53 : p3 ≤ 53 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp3_in
    rcases hp3_in with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hc3_def : c3.Deficient := proper_divisor_deficient hdef
    (by rw [hn]; exact ⟨p4 ^ e4 * p5 ^ e5 * p6 ^ e6, by dsimp only [c3, c2]; ring⟩)
    (by rw [hn]; have hpos : 0 < c3 := by dsimp only [c3, c2]; have := hp3.pos; positivity
        have h1 : 1 < p4 ^ e4 * p5 ^ e5 * p6 ^ e6 :=
          Nat.one_lt_mul_iff.mpr ⟨Nat.mul_pos (pow_pos hp4.pos _) (pow_pos hp5.pos _), pow_pos hp6.pos _,
            Or.inr (one_lt_pow₀ hp6.one_lt (by omega))⟩
        have heq : c3 * (p4 ^ e4 * p5 ^ e5 * p6 ^ e6) = 3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 := by
          dsimp only [c3, c2]; ring
        rw [← heq]; exact lt_mul_of_one_lt_right hpos h1)
  have hc2_def : c2.Deficient := proper_divisor_deficient hdef
    (by rw [hn]; exact ⟨p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6, by dsimp only [c2]; ring⟩)
    (by rw [hn]; have hpos : 0 < c2 := by dsimp only [c2]; positivity
        have h1 : 1 < p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 :=
          Nat.one_lt_mul_iff.mpr ⟨Nat.mul_pos (Nat.mul_pos (pow_pos hp3.pos _) (pow_pos hp4.pos _)) (pow_pos hp5.pos _),
            pow_pos hp6.pos _, Or.inr (one_lt_pow₀ hp6.one_lt (by omega))⟩
        have heq : c2 * (p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) = 3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 := by
          dsimp only [c2]; ring
        rw [← heq]; exact lt_mul_of_one_lt_right hpos h1)
  -- Show p3 != 11 (since 3^3 * 5^2 * 11 = 7425 is already abundant!)
  have hp3_ge13 : 13 ≤ p3 := by
    by_contra! hlt
    have hp3_11' : p3 = 11 := by
      interval_cases p3
      · rfl
      · exact absurd hp3 (by decide)
    subst hp3_11'
    have h7425_dvd : 7425 ∣ n := by
      rw [hn]
      have h1 : 27 ∣ 3 ^ e1 := by
        have : 3 ^ e1 = 3 ^ 3 * 3 ^ (e1 - 3) := by rw [← pow_add, Nat.add_sub_of_le he1]
        exact ⟨3 ^ (e1 - 3), by rw [this]; norm_num⟩
      have h2 : 25 ∣ 5 ^ e2 := by
        have : 5 ^ e2 = 5 ^ 2 * 5 ^ (e2 - 2) := by rw [← pow_add, Nat.add_sub_of_le he2]
        exact ⟨5 ^ (e2 - 2), by rw [this]; norm_num⟩
      have h3 : 11 ∣ 11 ^ e3 := dvd_pow_self 11 (by omega)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (Nat.mul_dvd_mul (Nat.mul_dvd_mul h1 h2) h3) _) _) _
    have h7425_lt : 7425 < n := by
      have hle : 7425 ≤ c3 := by
        have h1 : 27 ≤ 3 ^ e1 := by calc 27 = 3 ^ 3 := by decide
          _ ≤ 3 ^ e1 := Nat.pow_le_pow_right (by decide) he1
        have h2 : 25 ≤ 5 ^ e2 := by calc 25 = 5 ^ 2 := by decide
          _ ≤ 5 ^ e2 := Nat.pow_le_pow_right (by decide) he2
        have h3 : 11 ≤ 11 ^ e3 := le_self_pow₀ (by decide) (by omega)
        have : 27 * 25 * 11 ≤ c3 := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
        omega
      have hc3_lt : c3 < n := by
        rw [hn]; have hpos : 0 < c3 := by omega
        have h1 : 1 < p4 ^ e4 * p5 ^ e5 * p6 ^ e6 :=
          Nat.one_lt_mul_iff.mpr ⟨Nat.mul_pos (pow_pos hp4.pos _) (pow_pos hp5.pos _), pow_pos hp6.pos _,
            Or.inr (one_lt_pow₀ hp6.one_lt (by omega))⟩
        have heq : c3 * (p4 ^ e4 * p5 ^ e5 * p6 ^ e6) = 3 ^ e1 * 5 ^ e2 * 11 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 := by
          dsimp only [c3, c2]; ring
        rw [← heq]; exact lt_mul_of_one_lt_right hpos h1
      omega
    have hdef7425 := deficient_sum_divisors (proper_divisor_deficient hdef h7425_dvd h7425_lt)
    have hsig7425 : ∑ d ∈ (7425 : ℕ).divisors, d = 14880 := by
      rw [sigma_eq_prod_three (c := 7425) (p1 := 3) (e1 := 3) (p2 := 5) (e2 := 2) (p3 := 11) (e3 := 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)]
      norm_num [powerSum]
    omega
  -- Prove 200 * sigma(c3) <= 399 * c3, hence p4 <= 1250!
  have h200_s3 : 200 * (∑ d ∈ c3.divisors, d) ≤ 399 * c3 := by
    have hsig : ∑ d ∈ c3.divisors, d = powerSum 3 e1 * powerSum 5 e2 * powerSum p3 e3 :=
      sigma_eq_prod_three (by decide) (by decide) hp3 (by decide) (by omega) rfl
    rw [hsig]
    by_cases hp3_13 : p3 = 13
    · subst hp3_13
      have hab_trap : ∀ a b c, 3 ≤ a → 2 ≤ b → 1 ≤ c → a ≤ e1 → b ≤ e2 → c ≤ e3 →
          2 * (3 ^ a * 5 ^ b * 13 ^ c) < powerSum 3 a * powerSum 5 b * powerSum 13 c → False := by
        intro a b c ha3 hb2 hc1 hae hbe hce hgt
        have hdvd : 3 ^ a * 5 ^ b * 13 ^ c ∣ n := by
          rw [hn]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 hae) (pow_dvd_pow 5 hbe))
              (pow_dvd_pow 13 hce)) _) _) _
        have hlt : 3 ^ a * 5 ^ b * 13 ^ c < n := by
          have hle : 3 ^ a * 5 ^ b * 13 ^ c ≤ c3 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hae)
              (Nat.pow_le_pow_right (by decide) hbe)) (Nat.pow_le_pow_right (by decide) hce)
          have hpos : 0 < c3 := by dsimp only [c3, c2]; positivity
          have h1 : 1 < p4 ^ e4 * p5 ^ e5 * p6 ^ e6 :=
            Nat.one_lt_mul_iff.mpr ⟨Nat.mul_pos (pow_pos hp4.pos _) (pow_pos hp5.pos _), pow_pos hp6.pos _,
              Or.inr (one_lt_pow₀ hp6.one_lt (by omega))⟩
          have heq : c3 * (p4 ^ e4 * p5 ^ e5 * p6 ^ e6) = 3 ^ e1 * 5 ^ e2 * 13 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 := by
            dsimp only [c3, c2]; ring
          have hc3_lt : c3 < n := by rw [hn, ← heq]; exact lt_mul_of_one_lt_right hpos h1
          omega
        have hdef' := deficient_sum_divisors (proper_divisor_deficient hdef hdvd hlt)
        rw [sigma_eq_prod_three (by decide) (by decide) (by decide) (by decide) (by decide) rfl] at hdef'
        omega
      have he1_le4 : e1 ≤ 4 := by
        by_contra! h5
        exact hab_trap 5 2 1 (by decide) (by decide) (by decide) h5 he2 he3 (by norm_num [powerSum])
      by_cases he1_4 : e1 = 4
      · subst he1_4
        have he2_2 : e2 = 2 := by
          by_contra hne
          exact hab_trap 4 3 1 (by decide) (by decide) (by decide) le_rfl (by omega) he3 (by norm_num [powerSum])
        have he3_1 : e3 = 1 := by
          by_contra hne
          exact hab_trap 4 2 2 (by decide) (by decide) (by decide) le_rfl he2 (by omega) (by norm_num [powerSum])
        subst he2_2; subst he3_1; dsimp only [c3, c2]; norm_num [powerSum]
      · have he1_3 : e1 = 3 := by omega
        subst he1_3
        by_cases he2_2 : e2 = 2
        · subst he2_2
          have h13 := powerSum_step_le_ceil (p := 13) (b := 13) (e := e3) (by decide) le_rfl
          rw [show powerSum 3 3 = 40 by decide, show powerSum 5 2 = 31 by decide]
          dsimp only [c3, c2]; nlinarith
        · have he3_1 : e3 = 1 := by
            by_contra hne
            exact hab_trap 3 3 2 (by decide) (by decide) (by decide) le_rfl (by omega) (by omega) (by norm_num [powerSum])
          subst he3_1
          have h5 := powerSum_step_le_ceil (p := 5) (b := 5) (e := e2) (by decide) le_rfl
          rw [show powerSum 3 3 = 40 by decide, show powerSum 13 1 = 14 by decide]
          dsimp only [c3, c2]; nlinarith
    · have hp3_17 : 17 ≤ p3 := next_prime_ge 14 17 hp3 (by omega) (by decide)
      have h1 := powerSum_step_le_ceil (p := 3) (b := 3) (e := e1) (by decide) le_rfl
      have h2 := powerSum_step_le_ceil (p := 5) (b := 5) (e := e2) (by decide) le_rfl
      have h3 := powerSum_step_le_ceil (p := p3) (b := 17) (e := e3) (by decide) hp3_17
      have hprod' : 128 * (powerSum 3 e1 * powerSum 5 e2 * powerSum p3 e3) ≤
          255 * (3 ^ e1 * 5 ^ e2 * p3 ^ e3) := by
        calc 128 * (powerSum 3 e1 * powerSum 5 e2 * powerSum p3 e3)
            = (powerSum 3 e1 * 2) * (powerSum 5 e2 * 4) * (powerSum p3 e3 * 16) := by ring
          _ ≤ (3 * 3 ^ e1) * (5 * 5 ^ e2) * (17 * p3 ^ e3) :=
              Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
          _ = 255 * (3 ^ e1 * 5 ^ e2 * p3 ^ e3) := by ring
      dsimp only [c3, c2]; omega
  have hp4_le1250 : p4 ≤ 1250 := by
    by_contra! hgt
    have hcop_t : c3.Coprime (p4 ^ e4 * p5 ^ e5 * p6 ^ e6) := by
      have hf : ∀ q e, q.Prime → p3 < q → c3.Coprime (q ^ e) := fun q e hq hlt =>
        (((coprime_of_lt_prime (by decide) hq (by omega)).pow_left _).mul_left
          ((coprime_of_lt_prime (by decide) hq (by omega)).pow_left _)).mul_left
          ((coprime_of_lt_prime hp3 hq hlt).pow_left _) |>.pow_right e
      exact ((hf p4 e4 hp4 h34).mul_right (hf p5 e5 hp5 (by omega))).mul_right (hf p6 e6 hp6 (by omega))
    have hbd := ceil_bound_c3_tail ha hp4 hp5 hp6 h45 h56 hcop_t rfl
      (by rw [hn]; dsimp only [c3, c2]; ring)
      (by decide : 2 ≤ 1251) (by omega)
      (by decide : 2 ≤ 1253) (by have := odd_prime_step hp4 hp5 (by omega) h45; omega)
      (by decide : 2 ≤ 1255) (by have := odd_prime_step hp4 hp5 (by omega) h45; have := odd_prime_step hp5 hp6 (by omega) h56; omega)
    nlinarith
  -- Base 675 = 3^3 * 5^2 (A = 23, M = [2, 7, 11, 22])
  have hcard675 : (675 : ℕ).divisors.card = 12 :=
    card_divisors_of_two (b := 675) (p1 := 3) (e1 := 3) (p2 := 5) (e2 := 2)
      (by decide) (by decide) (by decide) (by decide)
  obtain ⟨hA1, hMlt, hdense675, hcov675⟩ := checkBaseDivList_sound (by decide) hcard675 base_675
  have hsp675 : ∑ d ∈ (675 : ℕ).properDivisors, d = 565 := by
    rw [sp_of_two (b := 675) (p1 := 3) (e1 := 3) (p2 := 5) (e2 := 2)
      (by decide) (by decide) (by decide) (by decide)]
    decide
  have hcrs3 := checkCRS_sound (by decide : (25 : ℕ) ≠ 0) (by decide : 0 < 3) crs_25_3
  have hcrs5 := checkCRS_sound (by decide : (27 : ℕ) ≠ 0) (by decide : 0 < 5) crs_27_5
  -- Scale 675 -> 3^e1 * 25 -> 3^e1 * 5^e2 -> c3!
  have hcov_e1 : ∀ k, k ≤ (∑ d ∈ (3 ^ e1 * 25).properDivisors, d) - 23 → k ∉ ([2, 7, 11, 22] : List ℕ) →
      IsSubsetSum (3 ^ e1 * 25).properDivisors k :=
    properDivisors_covers_crs_pow (q := 3) (e0 := 3) (u := 25) (A := 23) (R := 5) (M := [2, 7, 11, 22])
      (by decide) (by decide) (by decide) he1 (by decide) (by decide) hMlt
      (by rw [show 3 ^ 3 * 25 = 675 by decide, hsp675]; decide)
      (by rw [show 3 ^ 3 * 25 = 675 by decide, hsp675]; decide) hcrs3
      (by rw [show 3 ^ 3 * 25 = 675 by decide]; exact hcov675)
  have hsp_e1_ge : 565 ≤ ∑ d ∈ (5 ^ 2 * 3 ^ e1).properDivisors, d := by
    have heq : 5 ^ 2 * 3 ^ e1 = 675 * 3 ^ (e1 - 3) := by
      have h1 : 3 ^ e1 = 3 ^ 3 * 3 ^ (e1 - 3) := by rw [← pow_add, Nat.add_sub_of_le he1]
      rw [h1]; ring
    rw [heq, ← hsp675]
    exact sum_properDivisors_mono_mul (by decide) (Nat.one_le_pow _ _ (by decide))
  have hcrs5_u := crs_mono_dvd (u := 27) (v := 3 ^ e1)
    (by have : 3 ^ e1 = 3 ^ 3 * 3 ^ (e1 - 3) := by rw [← pow_add, Nat.add_sub_of_le he1]
        exact ⟨3 ^ (e1 - 3), by rw [this]; norm_num⟩)
    (pow_pos (by decide) _).ne' hcrs5
  have hcov_c2 : ∀ k, k ≤ (∑ d ∈ c2.properDivisors, d) - 23 → k ∉ ([2, 7, 11, 22] : List ℕ) →
      IsSubsetSum c2.properDivisors k := by
    have heq : c2 = 5 ^ e2 * 3 ^ e1 := by dsimp only [c2]; ring
    have heq0 : 5 ^ 2 * 3 ^ e1 = 3 ^ e1 * 25 := by ring
    rw [heq]
    exact properDivisors_covers_crs_pow (q := 5) (e0 := 2) (u := 3 ^ e1) (A := 23) (R := 12) (M := [2, 7, 11, 22])
      (by decide) (by decide) (by decide) he2
      ((by decide : (5 : ℕ).Coprime 3).pow_right e1)
      (by have : 27 ≤ 3 ^ e1 := by calc 27 = 3 ^ 3 := by decide
            _ ≤ 3 ^ e1 := Nat.pow_le_pow_right (by decide) he1
          omega)
      hMlt (by omega) (by omega) hcrs5_u (by rw [heq0]; exact hcov_e1)
  have hsp_c2_ge : 565 ≤ ∑ d ∈ c2.properDivisors, d := by
    have heq : c2 = 675 * (3 ^ (e1 - 3) * 5 ^ (e2 - 2)) := by
      have h1 : 3 ^ e1 = 3 ^ 3 * 3 ^ (e1 - 3) := by rw [← pow_add, Nat.add_sub_of_le he1]
      have h2 : 5 ^ e2 = 5 ^ 2 * 5 ^ (e2 - 2) := by rw [← pow_add, Nat.add_sub_of_le he2]
      dsimp only [c2]; rw [h1, h2]; ring
    rw [heq, ← hsp675]
    exact sum_properDivisors_mono_mul (by decide) (Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _))
  have h3c2 : 3 * c2 ≤ 2 * ∑ d ∈ c2.divisors, d := by
    have hsig : ∑ d ∈ c2.divisors, d = powerSum 3 e1 * powerSum 5 e2 :=
      sigma_eq_prod_two (by decide) (by decide) (by decide) rfl
    have h1 : 40 * 3 ^ e1 ≤ 27 * powerSum 3 e1 := by
      have := powerSum_ratio_mono (p := 3) he1
      rw [show powerSum 3 3 = 40 by decide, show (3 : ℕ) ^ 3 = 27 by decide] at this; linarith
    have h2 : 31 * 5 ^ e2 ≤ 25 * powerSum 5 e2 := by
      have := powerSum_ratio_mono (p := 5) he2
      rw [show powerSum 5 2 = 31 by decide, show (5 : ℕ) ^ 2 = 25 by decide] at this; linarith
    have := Nat.mul_le_mul h1 h2
    rw [hsig]; dsimp only [c2]; nlinarith
  have hcop3 : p3.Coprime c2 :=
    ((coprime_of_lt_prime (by decide) hp3 (by omega)).symm.pow_right _).mul_right
      ((coprime_of_lt_prime (by decide) hp3 (by omega)).symm.pow_right _)
  have hS2 := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := c2)
  have hcov_c3 : ∀ k, k ≤ (∑ d ∈ c3.properDivisors, d) - 23 → k ∉ ([2, 7, 11, 22] : List ℕ) →
      IsSubsetSum c3.properDivisors k := by
    have heq : c3 = p3 ^ e3 * c2 := by dsimp only [c3]; ring
    rw [heq]
    exact properDivisors_covers_fresh_jump hp3 (by omega) hcop3 (by dsimp only [c2]; positivity)
      hc2_def hMlt (by decide) h3c2 (by omega) (by omega) (by omega) (Or.inl (by omega)) hcov_c2
  have hsp3_ge : 7000 ≤ ∑ d ∈ c3.properDivisors, d := by
    have hsig : ∑ d ∈ c3.divisors, d = powerSum 3 e1 * powerSum 5 e2 * powerSum p3 e3 :=
      sigma_eq_prod_three (by decide) (by decide) hp3 (by decide) (by omega) rfl
    have hS3 := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := c3)
    have h1 : 40 * 3 ^ e1 ≤ 27 * powerSum 3 e1 := by
      have := powerSum_ratio_mono (p := 3) he1
      rw [show powerSum 3 3 = 40 by decide, show (3 : ℕ) ^ 3 = 27 by decide] at this; linarith
    have h2 : 31 * 5 ^ e2 ≤ 25 * powerSum 5 e2 := by
      have := powerSum_ratio_mono (p := 5) he2
      rw [show powerSum 5 2 = 31 by decide, show (5 : ℕ) ^ 2 = 25 by decide] at this; linarith
    have h3 : p3 ^ e3 ≤ powerSum p3 e3 := by
      cases e3 with | zero => omega | succ j => simp only [powerSum]; omega
    have hc3_ge : 8775 ≤ c3 := by
      have ha1 : 27 ≤ 3 ^ e1 := by calc 27 = 3 ^ 3 := by decide
        _ ≤ 3 ^ e1 := Nat.pow_le_pow_right (by decide) he1
      have ha2 : 25 ≤ 5 ^ e2 := by calc 25 = 5 ^ 2 := by decide
        _ ≤ 5 ^ e2 := Nat.pow_le_pow_right (by decide) he2
      have ha3 : 13 ≤ p3 ^ e3 := le_trans hp3_ge13 (Nat.le_self_pow (by omega) _)
      have : 27 * 25 * 13 ≤ c3 := Nat.mul_le_mul (Nat.mul_le_mul ha1 ha2) ha3
      omega
    have hprod := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    rw [hsig] at hS3; dsimp only [c3, c2] at hS3 hc3_ge ⊢
    nlinarith
  have hdense_c3 : ∀ x, 1 ≤ x → x ≤ c3 → ∃ d, d ∣ c3 ∧ d ≤ x ∧ x ≤ 4 * d := by
    have heq : c3 = 675 * (3 ^ (e1 - 3) * 5 ^ (e2 - 2) * p3 ^ e3) := by
      have h1 : 3 ^ e1 = 3 ^ 3 * 3 ^ (e1 - 3) := by rw [← pow_add, Nat.add_sub_of_le he1]
      have h2 : 5 ^ e2 = 5 ^ 2 * 5 ^ (e2 - 2) := by rw [← pow_add, Nat.add_sub_of_le he2]
      dsimp only [c3, c2]; rw [h1, h2]; ring
    rw [heq]
    refine dense_divisors_mul_gen (by decide) (by decide)
      (Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _)) (pow_pos hp3.pos _))
      ?_ hdense675
    intro q hq
    have hq' := Nat.mem_primeFactors.mp hq
    rcases hq'.1.dvd_mul.mp hq'.2.1 with hq12 | hq3
    · rcases hq'.1.dvd_mul.mp hq12 with hq1 | hq2
      · have := (Nat.prime_dvd_prime_iff_eq hq'.1 (by decide)).mp (hq'.1.dvd_of_dvd_pow hq1); omega
      · have := (Nat.prime_dvd_prime_iff_eq hq'.1 (by decide)).mp (hq'.1.dvd_of_dvd_pow hq2); omega
    · have := (Nat.prime_dvd_prime_iff_eq hq'.1 hp3).mp (hq'.1.dvd_of_dvd_pow hq3); omega
  have hdeltaM : (∑ d ∈ n.divisors, d) - 2 * n ∉ ([2, 7, 11, 22] : List ℕ) := fun hmem =>
    hdeltaM35 (by simp only [M35, List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢; omega)
  exact solve_from_c3_partB hn21 ha hdef hp3 hp4 hp5 hp6 h34 h45 h56 (by omega) (by omega)
    he3 he4 he5 he6 hp3_in hn hA1 (by decide) hMlt (by decide)
    (by dsimp only [c3, c2] at hsp3_ge; omega) (by dsimp only [c3, c2] at hsp3_ge; omega)
    hcov_c3 hdense_c3 hd3_m hdeltaM

/- Helper: scale a 3-prime base b = 3^e10 * 5^e20 * p3^e30 to c3 = 3^e1 * 5^e2 * p3^e3 -/
private lemma scale_c3_3_p3 {p3 e10 e20 e30 e1 e3 A R3 Rp3 : ℕ} {M : List ℕ}
    (hp3 : p3.Prime) (hp3_11 : 11 ≤ p3) (hp3_le53 : p3 ≤ 53)
    (he10 : 1 ≤ e10) (he1 : e10 ≤ e1) (he20 : 1 ≤ e20) (he30 : 1 ≤ e30) (he3 : e30 ≤ e3)
    (hMlt : ∀ x ∈ M, x < A)
    (hsp0 : R3 + 3 * A ≤ (∑ d ∈ (3 ^ e10 * 5 ^ e20 * p3 ^ e30).properDivisors, d) - A + 1)
    (hsp0_p : Rp3 + p3 * A ≤ (∑ d ∈ (3 ^ e10 * 5 ^ e20 * p3 ^ e30).properDivisors, d) - A + 1)
    (h3A : 3 * A ≤ ∑ d ∈ (3 ^ e10 * 5 ^ e20 * p3 ^ e30).properDivisors, d)
    (hcrs3 : ∀ r < 3, ∃ s ≤ R3, s % 3 = r ∧ IsSubsetSum (5 ^ e20 : ℕ).divisors s)
    (hcrsp : ∀ r < p3, ∃ s ≤ Rp3, s % p3 = r ∧ IsSubsetSum (3 ^ e10 * 5 ^ e20 : ℕ).divisors s)
    (hcov0 : ∀ k, k ≤ (∑ d ∈ (3 ^ e10 * 5 ^ e20 * p3 ^ e30).properDivisors, d) - A → k ∉ M →
      IsSubsetSum (3 ^ e10 * 5 ^ e20 * p3 ^ e30).properDivisors k)
    (hdense0 : ∀ x, 1 ≤ x → x ≤ 3 ^ e10 * 5 ^ e20 * p3 ^ e30 →
      ∃ d, d ∣ 3 ^ e10 * 5 ^ e20 * p3 ^ e30 ∧ d ≤ x ∧ x ≤ 3 * d) :
    (∀ k, k ≤ (∑ d ∈ (3 ^ e1 * 5 ^ e20 * p3 ^ e3).properDivisors, d) - A → k ∉ M →
      IsSubsetSum (3 ^ e1 * 5 ^ e20 * p3 ^ e3).properDivisors k) ∧
    (∀ x, 1 ≤ x → x ≤ 3 ^ e1 * 5 ^ e20 * p3 ^ e3 →
      ∃ d, d ∣ 3 ^ e1 * 5 ^ e20 * p3 ^ e3 ∧ d ≤ x ∧ x ≤ 4 * d) := by
  set b := 3 ^ e10 * 5 ^ e20 * p3 ^ e30
  have hb_pos : 0 < b := by dsimp only [b]; positivity
  have hcrs3_u := crs_mono_dvd (u := 5 ^ e20) (v := 5 ^ e20 * p3 ^ e30)
    (dvd_mul_right _ _) (Nat.mul_pos (pow_pos (by decide) _) (pow_pos hp3.pos _)).ne' hcrs3
  have hcov_e1 : ∀ k, k ≤ (∑ d ∈ (3 ^ e1 * 5 ^ e20 * p3 ^ e30).properDivisors, d) - A → k ∉ M →
      IsSubsetSum (3 ^ e1 * 5 ^ e20 * p3 ^ e30).properDivisors k := by
    have heq : 3 ^ e1 * 5 ^ e20 * p3 ^ e30 = 3 ^ e1 * (5 ^ e20 * p3 ^ e30) := by ring
    have heq0 : 3 ^ e10 * (5 ^ e20 * p3 ^ e30) = b := by dsimp only [b]; ring
    rw [heq]
    exact properDivisors_covers_crs_pow (q := 3) (e0 := e10) (u := 5 ^ e20 * p3 ^ e30)
      (by decide) (by decide) he10 he1
      (((by decide : (3 : ℕ).Coprime 5).pow_right _).mul_right
        ((coprime_of_lt_prime (by decide) hp3 (by omega)).pow_right _))
      (by have h5 : 5 ≤ 5 ^ e20 := le_self_pow₀ (by decide) (by omega)
          have hp : 1 ≤ p3 ^ e30 := Nat.one_le_pow _ _ hp3.pos; nlinarith)
      hMlt (by rw [heq0]; exact hsp0) (by rw [heq0]; exact h3A) hcrs3_u (by rw [heq0]; exact hcov0)
  have hsp_e1_mono : ∑ d ∈ b.properDivisors, d ≤ ∑ d ∈ (p3 ^ e30 * (3 ^ e1 * 5 ^ e20)).properDivisors, d := by
    have heq : p3 ^ e30 * (3 ^ e1 * 5 ^ e20) = b * 3 ^ (e1 - e10) := by
      have h1 : 3 ^ e1 = 3 ^ e10 * 3 ^ (e1 - e10) := by rw [← pow_add, Nat.add_sub_of_le he1]
      dsimp only [b]; rw [h1]; ring
    rw [heq]
    exact sum_properDivisors_mono_mul hb_pos (Nat.one_le_pow _ _ (by decide))
  have hcrsp_u := crs_mono_dvd (u := 3 ^ e10 * 5 ^ e20) (v := 3 ^ e1 * 5 ^ e20)
    (Nat.mul_dvd_mul_right (pow_dvd_pow 3 he1) _)
    (Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _)).ne' hcrsp
  have hcov_c3 : ∀ k, k ≤ (∑ d ∈ (3 ^ e1 * 5 ^ e20 * p3 ^ e3).properDivisors, d) - A → k ∉ M →
      IsSubsetSum (3 ^ e1 * 5 ^ e20 * p3 ^ e3).properDivisors k := by
    have heq : 3 ^ e1 * 5 ^ e20 * p3 ^ e3 = p3 ^ e3 * (3 ^ e1 * 5 ^ e20) := by ring
    have heq0 : p3 ^ e30 * (3 ^ e1 * 5 ^ e20) = 3 ^ e1 * 5 ^ e20 * p3 ^ e30 := by ring
    rw [heq]
    exact properDivisors_covers_crs_pow (q := p3) (e0 := e30) (u := 3 ^ e1 * 5 ^ e20)
      hp3 (by omega) he30 he3
      (((coprime_of_lt_prime (by decide) hp3 (by omega)).symm.pow_right _).mul_right
        ((coprime_of_lt_prime (by decide) hp3 (by omega)).symm.pow_right _))
      (by have : 3 ≤ 3 ^ e1 := le_self_pow₀ (by decide) (by omega)
          have : 5 ≤ 5 ^ e20 := le_self_pow₀ (by decide) (by omega); nlinarith)
      hMlt (by omega) (by omega) hcrsp_u (by rw [heq0]; exact hcov_e1)
  have hdense_c3 : ∀ x, 1 ≤ x → x ≤ 3 ^ e1 * 5 ^ e20 * p3 ^ e3 →
      ∃ d, d ∣ 3 ^ e1 * 5 ^ e20 * p3 ^ e3 ∧ d ≤ x ∧ x ≤ 4 * d := by
    have heq : 3 ^ e1 * 5 ^ e20 * p3 ^ e3 = b * (3 ^ (e1 - e10) * p3 ^ (e3 - e30)) := by
      have h1 : 3 ^ e1 = 3 ^ e10 * 3 ^ (e1 - e10) := by rw [← pow_add, Nat.add_sub_of_le he1]
      have h3 : p3 ^ e3 = p3 ^ e30 * p3 ^ (e3 - e30) := by rw [← pow_add, Nat.add_sub_of_le he3]
      dsimp only [b]; rw [h1, h3]; ring
    have hb_ge : 165 ≤ b := by
      have h1 : 3 ≤ 3 ^ e10 := le_self_pow₀ (by decide) (by omega)
      have h2 : 5 ≤ 5 ^ e20 := le_self_pow₀ (by decide) (by omega)
      have h3 : 11 ≤ p3 ^ e30 := le_trans hp3_11 (le_self_pow₀ hp3.pos (by omega))
      have : 3 * 5 * 11 ≤ b := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
      omega
    rw [heq]
    refine dense_divisors_mul_gen (by omega) (by decide)
      (Nat.mul_pos (pow_pos (by decide) _) (pow_pos hp3.pos _)) ?_ hdense0
    intro q hq
    have hq' := Nat.mem_primeFactors.mp hq
    rcases hq'.1.dvd_mul.mp hq'.2.1 with hq1 | hq2
    · have := (Nat.prime_dvd_prime_iff_eq hq'.1 (by decide)).mp (hq'.1.dvd_of_dvd_pow hq1); omega
    · have := (Nat.prime_dvd_prime_iff_eq hq'.1 hp3).mp (hq'.1.dvd_of_dvd_pow hq2); omega
  exact ⟨hcov_c3, hdense_c3⟩

private lemma scale_c3_5_p3 {p3 e2 e3 A R5 Rp3 : ℕ} {M : List ℕ}
    (hp3 : p3.Prime) (hp3_11 : 11 ≤ p3) (hp3_le53 : p3 ≤ 53)
    (he2 : 2 ≤ e2) (he3 : 1 ≤ e3)
    (hMlt : ∀ x ∈ M, x < A)
    (hsp0 : R5 + 5 * A ≤ (∑ d ∈ (3 ^ 2 * 5 ^ 2 * p3 ^ 1).properDivisors, d) - A + 1)
    (hsp0_p : Rp3 + p3 * A ≤ (∑ d ∈ (3 ^ 2 * 5 ^ 2 * p3 ^ 1).properDivisors, d) - A + 1)
    (h3A : 3 * A ≤ ∑ d ∈ (3 ^ 2 * 5 ^ 2 * p3 ^ 1).properDivisors, d)
    (hcrs5 : ∀ r < 5, ∃ s ≤ R5, s % 5 = r ∧ IsSubsetSum (9 : ℕ).divisors s)
    (hcrsp : ∀ r < p3, ∃ s ≤ Rp3, s % p3 = r ∧ IsSubsetSum (225 : ℕ).divisors s)
    (hcov0 : ∀ k, k ≤ (∑ d ∈ (3 ^ 2 * 5 ^ 2 * p3 ^ 1).properDivisors, d) - A → k ∉ M →
      IsSubsetSum (3 ^ 2 * 5 ^ 2 * p3 ^ 1).properDivisors k)
    (hdense0 : ∀ x, 1 ≤ x → x ≤ 3 ^ 2 * 5 ^ 2 * p3 ^ 1 →
      ∃ d, d ∣ 3 ^ 2 * 5 ^ 2 * p3 ^ 1 ∧ d ≤ x ∧ x ≤ 3 * d) :
    (∀ k, k ≤ (∑ d ∈ (3 ^ 2 * 5 ^ e2 * p3 ^ e3).properDivisors, d) - A → k ∉ M →
      IsSubsetSum (3 ^ 2 * 5 ^ e2 * p3 ^ e3).properDivisors k) ∧
    (∀ x, 1 ≤ x → x ≤ 3 ^ 2 * 5 ^ e2 * p3 ^ e3 →
      ∃ d, d ∣ 3 ^ 2 * 5 ^ e2 * p3 ^ e3 ∧ d ≤ x ∧ x ≤ 4 * d) := by
  set b := 3 ^ 2 * 5 ^ 2 * p3 ^ 1
  have hb_pos : 0 < b := by dsimp only [b]; positivity
  have hcrs5_u := crs_mono_dvd (u := 9) (v := 9 * p3) (dvd_mul_right _ _)
    (Nat.mul_pos (by decide) hp3.pos).ne' hcrs5
  have hcov_e2 : ∀ k, k ≤ (∑ d ∈ (3 ^ 2 * 5 ^ e2 * p3 ^ 1).properDivisors, d) - A → k ∉ M →
      IsSubsetSum (3 ^ 2 * 5 ^ e2 * p3 ^ 1).properDivisors k := by
    have heq : 3 ^ 2 * 5 ^ e2 * p3 ^ 1 = 5 ^ e2 * (9 * p3) := by ring
    have heq0 : 5 ^ 2 * (9 * p3) = b := by dsimp only [b]; ring
    rw [heq]
    exact properDivisors_covers_crs_pow (q := 5) (e0 := 2) (u := 9 * p3)
      (by decide) (by decide) (by decide) he2
      ((by decide : (5 : ℕ).Coprime 9).mul_right (coprime_of_lt_prime (by decide) hp3 (by omega)))
      (by omega) hMlt (by rw [heq0]; exact hsp0) (by rw [heq0]; exact h3A) hcrs5_u
      (by rw [heq0]; exact hcov0)
  have hsp_e2_mono : ∑ d ∈ b.properDivisors, d ≤ ∑ d ∈ (p3 ^ 1 * (3 ^ 2 * 5 ^ e2)).properDivisors, d := by
    have heq : p3 ^ 1 * (3 ^ 2 * 5 ^ e2) = b * 5 ^ (e2 - 2) := by
      have h2 : 5 ^ e2 = 5 ^ 2 * 5 ^ (e2 - 2) := by rw [← pow_add, Nat.add_sub_of_le he2]
      dsimp only [b]; rw [h2]; ring
    rw [heq]
    exact sum_properDivisors_mono_mul hb_pos (Nat.one_le_pow _ _ (by decide))
  have hcrsp_u := crs_mono_dvd (u := 225) (v := 3 ^ 2 * 5 ^ e2)
    (by have h2 : 5 ^ e2 = 5 ^ 2 * 5 ^ (e2 - 2) := by rw [← pow_add, Nat.add_sub_of_le he2]
        exact ⟨5 ^ (e2 - 2), by rw [h2]; ring⟩)
    (Nat.mul_pos (by decide) (pow_pos (by decide) _)).ne' hcrsp
  have hcov_c3 : ∀ k, k ≤ (∑ d ∈ (3 ^ 2 * 5 ^ e2 * p3 ^ e3).properDivisors, d) - A → k ∉ M →
      IsSubsetSum (3 ^ 2 * 5 ^ e2 * p3 ^ e3).properDivisors k := by
    have heq : 3 ^ 2 * 5 ^ e2 * p3 ^ e3 = p3 ^ e3 * (3 ^ 2 * 5 ^ e2) := by ring
    have heq0 : p3 ^ 1 * (3 ^ 2 * 5 ^ e2) = 3 ^ 2 * 5 ^ e2 * p3 ^ 1 := by ring
    rw [heq]
    exact properDivisors_covers_crs_pow (q := p3) (e0 := 1) (u := 3 ^ 2 * 5 ^ e2)
      hp3 (by omega) le_rfl he3
      (((coprime_of_lt_prime (by decide) hp3 (by omega)).symm.pow_right 2).mul_right
        ((coprime_of_lt_prime (by decide) hp3 (by omega)).symm.pow_right e2))
      (by have : 25 ≤ 5 ^ e2 := by calc 25 = 5 ^ 2 := by decide
            _ ≤ 5 ^ e2 := Nat.pow_le_pow_right (by decide) he2
          omega)
      hMlt (by omega) (by omega) hcrsp_u (by rw [heq0]; exact hcov_e2)
  have hdense_c3 : ∀ x, 1 ≤ x → x ≤ 3 ^ 2 * 5 ^ e2 * p3 ^ e3 →
      ∃ d, d ∣ 3 ^ 2 * 5 ^ e2 * p3 ^ e3 ∧ d ≤ x ∧ x ≤ 4 * d := by
    have heq : 3 ^ 2 * 5 ^ e2 * p3 ^ e3 = b * (5 ^ (e2 - 2) * p3 ^ (e3 - 1)) := by
      have h2 : 5 ^ e2 = 5 ^ 2 * 5 ^ (e2 - 2) := by rw [← pow_add, Nat.add_sub_of_le he2]
      have h3 : p3 ^ e3 = p3 ^ 1 * p3 ^ (e3 - 1) := by rw [← pow_add, Nat.add_sub_of_le he3]
      dsimp only [b]; rw [h2, h3]; ring
    have hb_ge : 2475 ≤ b := by dsimp only [b]; rw [pow_one]; omega
    rw [heq]
    refine dense_divisors_mul_gen (by omega) (by decide)
      (Nat.mul_pos (pow_pos (by decide) _) (pow_pos hp3.pos _)) ?_ hdense0
    intro q hq
    have hq' := Nat.mem_primeFactors.mp hq
    rcases hq'.1.dvd_mul.mp hq'.2.1 with hq1 | hq2
    · have := (Nat.prime_dvd_prime_iff_eq hq'.1 (by decide)).mp (hq'.1.dvd_of_dvd_pow hq1); omega
    · have := (Nat.prime_dvd_prime_iff_eq hq'.1 hp3).mp (hq'.1.dvd_of_dvd_pow hq2); omega
  exact ⟨hcov_c3, hdense_c3⟩

/- Helper: upper bound on p4 when e2 = 1 or e1 = 2 -/
private lemma p4_ceil_bound_H2 {n p3 p4 p5 p6 e1 e2 e3 e4 e5 e6 num den b4 : ℕ}
    (ha : n.Abundant)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h53 : 5 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hn : n = 3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6)
    (hfrac : powerSum 3 e1 * powerSum 5 e2 * powerSum p3 e3 * den ≤ num * (3 ^ e1 * 5 ^ e2 * p3 ^ e3))
    (hden_pos : 0 < den)
    (hb4 : 2 ≤ b4) (hfail : num * b4 * (b4 + 2) * (b4 + 4) ≤ 2 * den * (b4 - 1) * (b4 + 1) * (b4 + 3)) :
    p4 < b4 := by
  by_contra! hge
  set c3 := 3 ^ e1 * 5 ^ e2 * p3 ^ e3
  have hcop_t : c3.Coprime (p4 ^ e4 * p5 ^ e5 * p6 ^ e6) := by
    have hf : ∀ q e, q.Prime → p3 < q → c3.Coprime (q ^ e) := fun q e hq hlt =>
      (((coprime_of_lt_prime (by decide) hq (by omega)).pow_left _).mul_left
        ((coprime_of_lt_prime (by decide) hq (by omega)).pow_left _)).mul_left
        ((coprime_of_lt_prime hp3 hq hlt).pow_left _) |>.pow_right e
    exact ((hf p4 e4 hp4 h34).mul_right (hf p5 e5 hp5 (by omega))).mul_right (hf p6 e6 hp6 (by omega))
  have hs3 : ∑ d ∈ c3.divisors, d = powerSum 3 e1 * powerSum 5 e2 * powerSum p3 e3 :=
    sigma_eq_prod_three (by decide) (by decide) hp3 (by decide) h53 rfl
  have hp5_ge : b4 + 2 ≤ p5 := by have := odd_prime_step hp4 hp5 (by omega) h45; omega
  have hp6_ge : b4 + 4 ≤ p6 := by have := odd_prime_step hp5 hp6 (by omega) h56; omega
  have hceil := ceil_bound_c3_tail ha hp4 hp5 hp6 h45 h56 hcop_t hs3
    (by rw [hn]; dsimp only [c3]; ring)
    hb4 hge (by omega : 2 ≤ b4 + 2) hp5_ge (by omega : 2 ≤ b4 + 4) hp6_ge
  rw [show b4 + 2 - 1 = b4 + 1 by omega, show b4 + 4 - 1 = b4 + 3 by omega] at hceil
  have hm1 : 2 * c3 * (b4 - 1) * (b4 + 1) * (b4 + 3) * den <
      (powerSum 3 e1 * powerSum 5 e2 * powerSum p3 e3) * b4 * (b4 + 2) * (b4 + 4) * den :=
    Nat.mul_lt_mul_of_pos_right hceil hden_pos
  have hm2 : (powerSum 3 e1 * powerSum 5 e2 * powerSum p3 e3 * den) * (b4 * (b4 + 2) * (b4 + 4)) ≤
      (num * c3) * (b4 * (b4 + 2) * (b4 + 4)) := Nat.mul_le_mul_right _ hfrac
  have hL : 2 * c3 * (b4 - 1) * (b4 + 1) * (b4 + 3) * den =
      c3 * (2 * den * (b4 - 1) * (b4 + 1) * (b4 + 3)) := by ring
  have hM : (powerSum 3 e1 * powerSum 5 e2 * powerSum p3 e3) * b4 * (b4 + 2) * (b4 + 4) * den =
      (powerSum 3 e1 * powerSum 5 e2 * powerSum p3 e3 * den) * (b4 * (b4 + 2) * (b4 + 4)) := by ring
  have hR : (num * c3) * (b4 * (b4 + 2) * (b4 + 4)) = c3 * (num * b4 * (b4 + 2) * (b4 + 4)) := by ring
  have hlt : c3 * (2 * den * (b4 - 1) * (b4 + 1) * (b4 + 3)) < c3 * (num * b4 * (b4 + 2) * (b4 + 4)) := by
    linarith
  have := Nat.lt_of_mul_lt_mul_left hlt
  omega

/- Part B2: e1 >= 3, e2 = 1, p3 in [11, 13, 17, 19, 23, 29, 31] -/
set_option maxHeartbeats 1200000 in
private lemma solve_B_ge3_1 {n p3 p4 p5 p6 e1 e3 e4 e5 e6 : ℕ}
    (hn21 : n < 10 ^ 21) (ha : n.Abundant) (hdef : ∀ d ∈ n.properDivisors, d.Deficient)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (he1 : 3 ≤ e1) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hp3_in : p3 ∈ [11, 13, 17, 19, 23, 29, 31])
    (hn : n = 3 ^ e1 * 5 ^ 1 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) :
    n.Pseudoperfect := by
  have hp3_in12 : p3 ∈ [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp3_in ⊢
    rcases hp3_in with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
  have h3_sig_m : 3 ∣ ∑ d ∈ (3 ^ e1 * 5 ^ 1 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5).divisors, d := by
    have hp3_11 : 11 ≤ p3 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp3_in
      rcases hp3_in with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rw [sigma_eq_prod_five (by decide) (by decide) hp3 hp4 hp5 (by decide) (by omega) h34 h45 rfl,
      show powerSum 5 1 = 6 by decide]
    exact ⟨powerSum 3 e1 * 2 * powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5, by ring⟩
  have h3_m : 3 ∣ 3 ^ e1 * 5 ^ 1 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_pow_self 3 (by omega)) _) _) _) _
  have hm_def : (3 ^ e1 * 5 ^ 1 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5).Deficient :=
    proper_divisor_deficient hdef (by rw [hn]; exact ⟨p6 ^ e6, rfl⟩)
      (by rw [hn]; have := hp3.pos; have := hp4.pos; have := hp5.pos
          exact lt_mul_of_one_lt_right (by positivity) (one_lt_pow₀ hp6.one_lt (by omega)))
  have hd3_m : 3 ≤ 2 * (3 ^ e1 * 5 ^ 1 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) -
      ∑ d ∈ (3 ^ e1 * 5 ^ 1 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5).divisors, d := by
    have := deficient_sum_divisors hm_def
    obtain ⟨a, ha'⟩ := h3_m; obtain ⟨b, hb'⟩ := h3_sig_m; omega
  have h3_delta : 3 ∣ (∑ d ∈ n.divisors, d) - 2 * n := by
    have hp3_11 : 11 ≤ p3 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp3_in
      rcases hp3_in with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hsn : 3 ∣ ∑ d ∈ n.divisors, d := by
      rw [sigma_eq_prod_six (by decide) (by decide) hp3 hp4 hp5 hp6 (by decide) (by omega) h34 h45 h56 hn,
        show powerSum 5 1 = 6 by decide]
      exact ⟨powerSum 3 e1 * 2 * powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5 * powerSum p6 e6, by ring⟩
    exact Nat.dvd_sub hsn (dvd_mul_of_dvd_right (by rw [hn]; exact dvd_mul_of_dvd_left h3_m _) 2)
  have hcrs3 := checkCRS_sound (by decide : (5 : ℕ) ≠ 0) (by decide : 0 < 3) crs_5_3
  have hfrac : powerSum 3 e1 * powerSum 5 1 * powerSum p3 e3 * (2 * 5 * (p3 - 1)) ≤
      (3 * 6 * p3) * (3 ^ e1 * 5 ^ 1 * p3 ^ e3) := by
    have h1 := powerSum_step_le_ceil (p := 3) (b := 3) (e := e1) (by decide) le_rfl
    have h3 := powerSum_step_le_ceil (p := p3) (b := p3) (e := e3) hp3.two_le le_rfl
    rw [show powerSum 5 1 = 6 by decide, pow_one]
    have hprod := Nat.mul_le_mul h1 h3
    linarith
  have hrun : ∀ (b A Rp3 b4 : ℕ) (M : List ℕ),
      b = 3 ^ 3 * 5 ^ 1 * p3 ^ 1 → A ≤ 68 →
      checkBaseDivList b 16 (match p3 with | 11 => 8 | 13 => 7 | 17 => 6 | 19 => 8 | 23 => 9 | 29 => 10 | _ => 9) A M
        (divList3 3 3 5 1 p3 1) = true →
      checkCRS 135 Rp3 p3 (divList3 3 3 5 1 1 0) = true →
      (∀ t ∈ M, 2 ≤ t ∧ t - 1 ∉ M ∧ t - 2 ∉ M) →
      (∀ x ∈ M, x % 3 ≠ 0) →
      5 + 3 * A ≤ (∑ d ∈ b.properDivisors, d) - A + 1 →
      Rp3 + p3 * A ≤ (∑ d ∈ b.properDivisors, d) - A + 1 →
      3 * A ≤ ∑ d ∈ b.properDivisors, d →
      440 ≤ ∑ d ∈ b.properDivisors, d →
      2 * b4 ≤ (∑ d ∈ b.properDivisors, d) - 2 * A + 1 →
      2 ≤ b4 →
      3 * 6 * p3 * b4 * (b4 + 2) * (b4 + 4) ≤ 2 * (2 * 5 * (p3 - 1)) * (b4 - 1) * (b4 + 1) * (b4 + 3) →
      n.Pseudoperfect := by
    intro b A Rp3 b4 M hb_eq hA68 hbase_chk hcrs_chk hMgap hMmod3 hsp1 hsp2 h3A h440 hb4_sp hb4_2 hfail
    have hp3_11 : 11 ≤ p3 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp3_in
      rcases hp3_in with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hp3_53 : p3 ≤ 53 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp3_in
      rcases hp3_in with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hcard : b.divisors.card = 16 :=
      card_divisors_of_three (by decide) (by decide) hp3 (by decide) (by omega) hb_eq
    obtain ⟨hA1, hMlt, hdense0, hcov0⟩ := checkBaseDivList_sound (by rw [hb_eq]; positivity) hcard hbase_chk
    have hcrsp := checkCRS_sound (by decide : (135 : ℕ) ≠ 0) hp3.pos hcrs_chk
    rw [hb_eq] at hdense0 hcov0 hsp1 hsp2 h3A h440 hb4_sp
    obtain ⟨hcov_c3, hdense_c3⟩ := scale_c3_3_p3 hp3 hp3_11 hp3_53 (by decide) he1 le_rfl le_rfl he3
      hMlt hsp1 hsp2 h3A (by simpa using hcrs3) (by simpa using hcrsp) hcov0 hdense0
    have hp4_lt : p4 < b4 := p4_ceil_bound_H2 ha hp3 hp4 hp5 hp6 (by omega) h34 h45 h56 hn
      hfrac (by omega) hb4_2 hfail
    have hsp3_mono : ∑ d ∈ (3 ^ 3 * 5 ^ 1 * p3 ^ 1).properDivisors, d ≤
        ∑ d ∈ (3 ^ e1 * 5 ^ 1 * p3 ^ e3).properDivisors, d := by
      have heq : 3 ^ e1 * 5 ^ 1 * p3 ^ e3 = (3 ^ 3 * 5 ^ 1 * p3 ^ 1) * (3 ^ (e1 - 3) * p3 ^ (e3 - 1)) := by
        have h1 : 3 ^ e1 = 3 ^ 3 * 3 ^ (e1 - 3) := by rw [← pow_add, Nat.add_sub_of_le he1]
        have h3 : p3 ^ e3 = p3 ^ 1 * p3 ^ (e3 - 1) := by rw [← pow_add, Nat.add_sub_of_le he3]
        rw [h1, h3]; ring
      rw [heq]
      exact sum_properDivisors_mono_mul (by positivity) (Nat.mul_pos (pow_pos (by decide) _) (pow_pos hp3.pos _))
    have hdeltaM : (∑ d ∈ n.divisors, d) - 2 * n ∉ M := fun hmem =>
      hMmod3 _ hmem (Nat.mod_eq_zero_of_dvd h3_delta)
    exact solve_from_c3_partB hn21 ha hdef hp3 hp4 hp5 hp6 h34 h45 h56 (by omega) le_rfl he3 he4 he5 he6
      hp3_in12 hn hA1 hA68 hMlt hMgap (by omega) (by omega) hcov_c3 hdense_c3 hd3_m hdeltaM
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp3_in
  rcases hp3_in with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hsp : ∑ d ∈ (1485 : ℕ).properDivisors, d = 1395 := by
      rw [sp_of_three (b := 1485) (p1 := 3) (e1 := 3) (p2 := 5) (e2 := 1) (p3 := 11) (e3 := 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; decide
    exact hrun 1485 23 18 300 [2, 7, 22] (by decide) (by decide) base_27_5_11 crs_135_11
      (by decide) (by decide) (by rw [hsp]; decide) (by rw [hsp]; decide) (by rw [hsp]; decide)
      (by rw [hsp]; decide) (by rw [hsp]; decide) (by decide) (by decide)
  · have hsp : ∑ d ∈ (1755 : ℕ).properDivisors, d = 1605 := by
      rw [sp_of_three (b := 1755) (p1 := 3) (e1 := 3) (p2 := 5) (e2 := 1) (p3 := 13) (e3 := 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; decide
    exact hrun 1755 12 24 120 [2, 7, 11] (by decide) (by decide) base_27_5_13 crs_135_13
      (by decide) (by decide) (by rw [hsp]; decide) (by rw [hsp]; decide) (by rw [hsp]; decide)
      (by rw [hsp]; decide) (by rw [hsp]; decide) (by decide) (by decide)
  · have hsp : ∑ d ∈ (2295 : ℕ).properDivisors, d = 2025 := by
      rw [sp_of_three (b := 2295) (p1 := 3) (e1 := 3) (p2 := 5) (e2 := 1) (p3 := 17) (e3 := 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; decide
    exact hrun 2295 12 28 70 [2, 7, 11] (by decide) (by decide) base_27_5_17 crs_135_17
      (by decide) (by decide) (by rw [hsp]; decide) (by rw [hsp]; decide) (by rw [hsp]; decide)
      (by rw [hsp]; decide) (by rw [hsp]; decide) (by decide) (by decide)
  · have hsp : ∑ d ∈ (2565 : ℕ).properDivisors, d = 2235 := by
      rw [sp_of_three (b := 2565) (p1 := 3) (e1 := 3) (p2 := 5) (e2 := 1) (p3 := 19) (e3 := 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; decide
    exact hrun 2565 27 45 60 [2, 7, 11, 26] (by decide) (by decide) base_27_5_19 crs_135_19
      (by decide) (by decide) (by rw [hsp]; decide) (by rw [hsp]; decide) (by rw [hsp]; decide)
      (by rw [hsp]; decide) (by rw [hsp]; decide) (by decide) (by decide)
  · have hsp : ∑ d ∈ (3105 : ℕ).properDivisors, d = 2655 := by
      rw [sp_of_three (b := 3105) (p1 := 3) (e1 := 3) (p2 := 5) (e2 := 1) (p3 := 23) (e3 := 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; decide
    exact hrun 3105 35 57 50 [2, 7, 11, 22, 34] (by decide) (by decide) base_27_5_23 crs_135_23
      (by decide) (by decide) (by rw [hsp]; decide) (by rw [hsp]; decide) (by rw [hsp]; decide)
      (by rw [hsp]; decide) (by rw [hsp]; decide) (by decide) (by decide)
  · have hsp : ∑ d ∈ (3915 : ℕ).properDivisors, d = 3285 := by
      rw [sp_of_three (b := 3915) (p1 := 3) (e1 := 3) (p2 := 5) (e2 := 1) (p3 := 29) (e3 := 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; decide
    exact hrun 3915 68 55 45 [2, 7, 11, 22, 26, 67] (by decide) (by decide) base_27_5_29 crs_135_29
      (by decide) (by decide) (by rw [hsp]; decide) (by rw [hsp]; decide) (by rw [hsp]; decide)
      (by rw [hsp]; decide) (by rw [hsp]; decide) (by decide) (by decide)
  · have hsp : ∑ d ∈ (4185 : ℕ).properDivisors, d = 3495 := by
      rw [sp_of_three (b := 4185) (p1 := 3) (e1 := 3) (p2 := 5) (e2 := 1) (p3 := 31) (e3 := 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; decide
    exact hrun 4185 39 69 42 [2, 7, 11, 22, 26, 38] (by decide) (by decide) base_27_5_31 crs_135_31
      (by decide) (by decide) (by rw [hsp]; decide) (by rw [hsp]; decide) (by rw [hsp]; decide)
      (by rw [hsp]; decide) (by rw [hsp]; decide) (by decide) (by decide)

/- Part B3: e1 = 2, e2 = 1, p3 in [11, 13, 17, 19] -/
set_option maxHeartbeats 1200000 in
private lemma solve_B_2_1 {n p3 p4 p5 p6 e3 e4 e5 e6 : ℕ}
    (hn21 : n < 10 ^ 21) (ha : n.Abundant) (hdef : ∀ d ∈ n.properDivisors, d.Deficient)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hp3_in : p3 ∈ [11, 13, 17, 19])
    (hn : n = 3 ^ 2 * 5 ^ 1 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) :
    n.Pseudoperfect := by
  have hp3_in12 : p3 ∈ [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp3_in ⊢
    rcases hp3_in with rfl | rfl | rfl | rfl <;> tauto
  have hp3_11 : 11 ≤ p3 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp3_in
    rcases hp3_in with rfl | rfl | rfl | rfl <;> omega
  have h3_sig_m : 3 ∣ ∑ d ∈ (3 ^ 2 * 5 ^ 1 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5).divisors, d := by
    rw [sigma_eq_prod_five (by decide) (by decide) hp3 hp4 hp5 (by decide) (by omega) h34 h45 rfl,
      show powerSum 5 1 = 6 by decide]
    exact ⟨powerSum 3 2 * 2 * powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5, by ring⟩
  have h3_m : 3 ∣ 3 ^ 2 * 5 ^ 1 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (by decide : 3 ∣ 3 ^ 2) _) _) _) _
  have hm_def : (3 ^ 2 * 5 ^ 1 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5).Deficient :=
    proper_divisor_deficient hdef (by rw [hn]; exact ⟨p6 ^ e6, rfl⟩)
      (by rw [hn]; have := hp3.pos; have := hp4.pos; have := hp5.pos
          exact lt_mul_of_one_lt_right (by positivity) (one_lt_pow₀ hp6.one_lt (by omega)))
  have hd3_m : 3 ≤ 2 * (3 ^ 2 * 5 ^ 1 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) -
      ∑ d ∈ (3 ^ 2 * 5 ^ 1 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5).divisors, d := by
    have := deficient_sum_divisors hm_def
    obtain ⟨a, ha'⟩ := h3_m; obtain ⟨b, hb'⟩ := h3_sig_m; omega
  have h3_delta : 3 ∣ (∑ d ∈ n.divisors, d) - 2 * n := by
    have hsn : 3 ∣ ∑ d ∈ n.divisors, d := by
      rw [sigma_eq_prod_six (by decide) (by decide) hp3 hp4 hp5 hp6 (by decide) (by omega) h34 h45 h56 hn,
        show powerSum 5 1 = 6 by decide]
      exact ⟨powerSum 3 2 * 2 * powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5 * powerSum p6 e6, by ring⟩
    exact Nat.dvd_sub hsn (dvd_mul_of_dvd_right (by rw [hn]; exact dvd_mul_of_dvd_left h3_m _) 2)
  have hfrac : powerSum 3 2 * powerSum 5 1 * powerSum p3 e3 * (9 * 5 * (p3 - 1)) ≤
      (13 * 6 * p3) * (3 ^ 2 * 5 ^ 1 * p3 ^ e3) := by
    have h3 := powerSum_step_le_ceil (p := p3) (b := p3) (e := e3) hp3.two_le le_rfl
    rw [show powerSum 3 2 = 13 by decide, show powerSum 5 1 = 6 by decide]
    linarith
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp3_in
  rcases hp3_in with rfl | rfl | rfl | rfl
  · -- p3 = 11: base 495 = 9 * 5 * 11
    have hcard : (495 : ℕ).divisors.card = 12 :=
      card_divisors_of_three (b := 495) (p1 := 3) (e1 := 2) (p2 := 5) (e2 := 1) (p3 := 11) (e3 := 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨hA1, hMlt, hdense0, hcov0⟩ := checkBaseDivList_sound (by decide) hcard base_9_5_11
    have hsp0 : ∑ d ∈ (495 : ℕ).properDivisors, d = 441 := by
      rw [sp_of_three (b := 495) (p1 := 3) (e1 := 2) (p2 := 5) (e2 := 1) (p3 := 11) (e3 := 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; decide
    have hcrs := checkCRS_sound (by decide : (45 : ℕ) ≠ 0) (by decide : 0 < 11) crs_45_11
    have hcov_c3 : ∀ k, k ≤ (∑ d ∈ (3 ^ 2 * 5 ^ 1 * 11 ^ e3).properDivisors, d) - 23 → k ∉ ([2, 7, 22] : List ℕ) →
        IsSubsetSum (3 ^ 2 * 5 ^ 1 * 11 ^ e3).properDivisors k := by
      have heq : 3 ^ 2 * 5 ^ 1 * 11 ^ e3 = 11 ^ e3 * 45 := by ring
      rw [heq]
      exact properDivisors_covers_crs_pow (q := 11) (e0 := 1) (u := 45) (A := 23) (R := 18) (M := [2, 7, 22])
        (by decide) (by decide) le_rfl he3 (by decide) (by decide) hMlt
        (by rw [show 11 ^ 1 * 45 = 495 by decide, hsp0]; decide)
        (by rw [show 11 ^ 1 * 45 = 495 by decide, hsp0]; decide) hcrs
        (by rw [show 11 ^ 1 * 45 = 495 by decide]; exact hcov0)
    have hdense_c3 : ∀ x, 1 ≤ x → x ≤ 3 ^ 2 * 5 ^ 1 * 11 ^ e3 →
        ∃ d, d ∣ 3 ^ 2 * 5 ^ 1 * 11 ^ e3 ∧ d ≤ x ∧ x ≤ 4 * d := by
      have heq : 3 ^ 2 * 5 ^ 1 * 11 ^ e3 = 495 * 11 ^ (e3 - 1) := by
        have h1 : 11 ^ e3 = 11 * 11 ^ (e3 - 1) := by cases e3 with | zero => omega | succ j => simp [pow_succ']
        rw [h1]; ring
      rw [heq]
      exact dense_prime_pow_step (c := 495) (p := 11) (e := e3 - 1) (R0 := 3) (by decide) (by decide) (by decide) (by decide) hdense0
    have hp4_lt : p4 < 65 := p4_ceil_bound_H2 ha hp3 hp4 hp5 hp6 (by decide) h34 h45 h56 hn hfrac (by decide) (by decide) (by decide)
    have hsp3_mono : 441 ≤ ∑ d ∈ (3 ^ 2 * 5 ^ 1 * 11 ^ e3).properDivisors, d := by
      have heq : 3 ^ 2 * 5 ^ 1 * 11 ^ e3 = 495 * 11 ^ (e3 - 1) := by
        have h1 : 11 ^ e3 = 11 * 11 ^ (e3 - 1) := by cases e3 with | zero => omega | succ j => simp [pow_succ']
        rw [h1]; ring
      rw [heq, ← hsp0]; exact sum_properDivisors_mono_mul (by decide) (Nat.one_le_pow _ _ (by decide))
    have hdeltaM : (∑ d ∈ n.divisors, d) - 2 * n ∉ ([2, 7, 22] : List ℕ) := by
      intro hmem; have hmod := Nat.mod_eq_zero_of_dvd h3_delta
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; omega
    exact solve_from_c3_partB hn21 ha hdef hp3 hp4 hp5 hp6 h34 h45 h56 le_rfl le_rfl he3 he4 he5 he6
      hp3_in12 hn hA1 (by decide) hMlt (by decide) (by omega) (by omega) hcov_c3 hdense_c3 hd3_m hdeltaM
  · -- p3 = 13: e3 = 1 -> base 585; e3 >= 2 -> base 7605
    have hp4_lt : p4 < 48 := p4_ceil_bound_H2 ha hp3 hp4 hp5 hp6 (by decide) h34 h45 h56 hn hfrac (by decide) (by decide) (by decide)
    have hdeltaM : (∑ d ∈ n.divisors, d) - 2 * n ∉ ([2, 7, 11, 35] : List ℕ) := by
      intro hmem; have hmod := Nat.mod_eq_zero_of_dvd h3_delta
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; omega
    by_cases he3_1 : e3 = 1
    · subst he3_1
      have hcard : (585 : ℕ).divisors.card = 12 :=
        card_divisors_of_three (b := 585) (p1 := 3) (e1 := 2) (p2 := 5) (e2 := 1) (p3 := 13) (e3 := 1)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hA1, hMlt, hdense0, hcov0⟩ := checkBaseDivList_sound (by decide) hcard base_9_5_13
      have hsp0 : ∑ d ∈ (585 : ℕ).properDivisors, d = 507 := by
        rw [sp_of_three (b := 585) (p1 := 3) (e1 := 2) (p2 := 5) (e2 := 1) (p3 := 13) (e3 := 1)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; decide
      have heq585 : 3 ^ 2 * 5 ^ 1 * 13 ^ 1 = 585 := by decide
      have hdense4 : ∀ x, 1 ≤ x → x ≤ 3 ^ 2 * 5 ^ 1 * 13 ^ 1 →
          ∃ d, d ∣ 3 ^ 2 * 5 ^ 1 * 13 ^ 1 ∧ d ≤ x ∧ x ≤ 4 * d := fun x hx1 hxm => by
        rw [heq585] at hxm ⊢; obtain ⟨d, hd, h1, h2⟩ := hdense0 x hx1 hxm; exact ⟨d, hd, h1, by omega⟩
      exact solve_from_c3_partB hn21 ha hdef hp3 hp4 hp5 hp6 h34 h45 h56 le_rfl le_rfl le_rfl he4 he5 he6
        hp3_in12 hn hA1 (by decide) hMlt (by decide) (by rw [heq585, hsp0]; decide)
        (by rw [heq585, hsp0]; omega) (by rw [heq585]; exact hcov0) hdense4 hd3_m hdeltaM
    · have he3_2 : 2 ≤ e3 := by omega
      have hcard : (7605 : ℕ).divisors.card = 18 :=
        card_divisors_of_three (b := 7605) (p1 := 3) (e1 := 2) (p2 := 5) (e2 := 1) (p3 := 13) (e3 := 2)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hA1, hMlt, hdense0, hcov0⟩ := checkBaseDivList_sound (by decide) hcard base_9_5_169
      have hsp0 : ∑ d ∈ (7605 : ℕ).properDivisors, d = 6669 := by
        rw [sp_of_three (b := 7605) (p1 := 3) (e1 := 2) (p2 := 5) (e2 := 1) (p3 := 13) (e3 := 2)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; decide
      have hcrs := checkCRS_sound (by decide : (45 : ℕ) ≠ 0) (by decide : 0 < 13) crs_45_13
      have hcov_c3 : ∀ k, k ≤ (∑ d ∈ (3 ^ 2 * 5 ^ 1 * 13 ^ e3).properDivisors, d) - 36 → k ∉ ([2, 7, 11, 35] : List ℕ) →
          IsSubsetSum (3 ^ 2 * 5 ^ 1 * 13 ^ e3).properDivisors k := by
        have heq : 3 ^ 2 * 5 ^ 1 * 13 ^ e3 = 13 ^ e3 * 45 := by ring
        rw [heq]
        exact properDivisors_covers_crs_pow (q := 13) (e0 := 2) (u := 45) (A := 36) (R := 24) (M := [2, 7, 11, 35])
          (by decide) (by decide) (by decide) he3_2 (by decide) (by decide) hMlt
          (by rw [show 13 ^ 2 * 45 = 7605 by decide, hsp0]; decide)
          (by rw [show 13 ^ 2 * 45 = 7605 by decide, hsp0]; decide) hcrs
          (by rw [show 13 ^ 2 * 45 = 7605 by decide]; exact hcov0)
      have hdense_c3 : ∀ x, 1 ≤ x → x ≤ 3 ^ 2 * 5 ^ 1 * 13 ^ e3 →
          ∃ d, d ∣ 3 ^ 2 * 5 ^ 1 * 13 ^ e3 ∧ d ≤ x ∧ x ≤ 4 * d := by
        have heq : 3 ^ 2 * 5 ^ 1 * 13 ^ e3 = 7605 * 13 ^ (e3 - 2) := by
          have h1 : 13 ^ e3 = 13 ^ 2 * 13 ^ (e3 - 2) := by rw [← pow_add, Nat.add_sub_of_le he3_2]
          rw [h1]; ring
        rw [heq]
        exact dense_prime_pow_step (c := 7605) (p := 13) (e := e3 - 2) (R0 := 3) (by decide) (by decide) (by decide) (by decide) hdense0
      have hsp3_mono : 6669 ≤ ∑ d ∈ (3 ^ 2 * 5 ^ 1 * 13 ^ e3).properDivisors, d := by
        have heq : 3 ^ 2 * 5 ^ 1 * 13 ^ e3 = 7605 * 13 ^ (e3 - 2) := by
          have h1 : 13 ^ e3 = 13 ^ 2 * 13 ^ (e3 - 2) := by rw [← pow_add, Nat.add_sub_of_le he3_2]
          rw [h1]; ring
        rw [heq, ← hsp0]; exact sum_properDivisors_mono_mul (by decide) (Nat.one_le_pow _ _ (by decide))
      exact solve_from_c3_partB hn21 ha hdef hp3 hp4 hp5 hp6 h34 h45 h56 le_rfl le_rfl he3 he4 he5 he6
        hp3_in12 hn hA1 (by decide) hMlt (by decide) (by omega) (by omega) hcov_c3 hdense_c3 hd3_m hdeltaM
  · -- p3 = 17: p4 in {19, 23, 29, 31}, 4-prime bases 9*5*17*p4 (A = 12, M = [2, 7, 11])
    have hp4_lt37 : p4 < 37 := p4_ceil_bound_H2 ha hp3 hp4 hp5 hp6 (by decide) h34 h45 h56 hn hfrac (by decide) (by decide) (by decide)
    have hp4_cases : p4 = 19 ∨ p4 = 23 ∨ p4 = 29 ∨ p4 = 31 := by
      have : 18 ≤ p4 := by omega
      interval_cases p4
      all_goals first | (left; rfl) | (right; left; rfl) | (right; right; left; rfl) | (right; right; right; rfl) | (exfalso; exact absurd hp4 (by decide))
    have hdeltaM : (∑ d ∈ n.divisors, d) - 2 * n ∉ ([2, 7, 11] : List ℕ) := by
      intro hmem; have hmod := Nat.mod_eq_zero_of_dvd h3_delta
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; omega
    have hcrs17 := checkCRS_sound (by decide : (45 : ℕ) ≠ 0) (by decide : 0 < 17) crs_45_17
    have hrun17 : ∀ (b k Rp4 : ℕ), b = 3 ^ 2 * 5 ^ 1 * 17 ^ 1 * p4 ^ 1 →
        checkBaseDivList b 24 k 12 [2, 7, 11] (divList4 3 2 5 1 17 1 p4 1) = true →
        checkCRS 765 Rp4 p4 (divList3 3 2 5 1 17 1) = true →
        13000 ≤ ∑ d ∈ b.properDivisors, d → Rp4 ≤ 50 → n.Pseudoperfect := by
      intro b k Rp4 hb_eq hbase_chk hcrs_chk hsp_ge hRp4
      have hcard : b.divisors.card = 24 :=
        card_divisors_of_four (by decide) (by decide) (by decide) hp4 (by decide) (by decide) h34 hb_eq
      obtain ⟨hA1, hMlt, hdense0, hcov0⟩ := checkBaseDivList_sound (by rw [hb_eq]; positivity) hcard hbase_chk
      have hcrs17_u := crs_mono_dvd (u := 45) (v := 45 * p4) (dvd_mul_right _ _)
        (Nat.mul_pos (by decide) hp4.pos).ne' hcrs17
      have hcov_e3 : ∀ x, x ≤ (∑ d ∈ (17 ^ e3 * (45 * p4)).properDivisors, d) - 12 → x ∉ ([2, 7, 11] : List ℕ) →
          IsSubsetSum (17 ^ e3 * (45 * p4)).properDivisors x := by
        have heq0 : 17 ^ 1 * (45 * p4) = b := by rw [hb_eq]; ring
        exact properDivisors_covers_crs_pow (q := 17) (e0 := 1) (u := 45 * p4) (A := 12) (R := 28) (M := [2, 7, 11])
          (by decide) (by decide) le_rfl he3
          ((by decide : (17 : ℕ).Coprime 45).mul_right (coprime_of_lt_prime (by decide) hp4 h34))
          (by omega) hMlt (by rw [heq0]; omega) (by rw [heq0]; omega) hcrs17_u (by rw [heq0]; exact hcov0)
      have hcrsp4 := checkCRS_sound (by decide : (765 : ℕ) ≠ 0) hp4.pos hcrs_chk
      have hcrsp4_u := crs_mono_dvd (u := 765) (v := 45 * 17 ^ e3)
        (by have h1 : 17 ^ e3 = 17 * 17 ^ (e3 - 1) := by cases e3 with | zero => omega | succ j => simp [pow_succ']
            exact ⟨17 ^ (e3 - 1), by rw [h1]; ring⟩)
        (Nat.mul_pos (by decide) (pow_pos (by decide) _)).ne' hcrsp4
      have hsp_mid_ge : 13000 ≤ ∑ d ∈ (p4 ^ 1 * (45 * 17 ^ e3)).properDivisors, d := by
        have heq : p4 ^ 1 * (45 * 17 ^ e3) = b * 17 ^ (e3 - 1) := by
          have h1 : 17 ^ e3 = 17 * 17 ^ (e3 - 1) := by cases e3 with | zero => omega | succ j => simp [pow_succ']
          rw [hb_eq, h1]; ring
        rw [heq]; exact le_trans hsp_ge (sum_properDivisors_mono_mul (by rw [hb_eq]; positivity) (Nat.one_le_pow _ _ (by decide)))
      have hcov_c4 : ∀ x, x ≤ (∑ d ∈ (3 ^ 2 * 5 ^ 1 * 17 ^ e3 * p4 ^ e4).properDivisors, d) - 12 →
          x ∉ ([2, 7, 11] : List ℕ) → IsSubsetSum (3 ^ 2 * 5 ^ 1 * 17 ^ e3 * p4 ^ e4).properDivisors x := by
        have heq : 3 ^ 2 * 5 ^ 1 * 17 ^ e3 * p4 ^ e4 = p4 ^ e4 * (45 * 17 ^ e3) := by ring
        have heq0 : p4 ^ 1 * (45 * 17 ^ e3) = 17 ^ e3 * (45 * p4) := by ring
        rw [heq]
        exact properDivisors_covers_crs_pow (q := p4) (e0 := 1) (u := 45 * 17 ^ e3) (A := 12) (R := Rp4) (M := [2, 7, 11])
          hp4 (by omega) le_rfl he4
          ((((coprime_of_lt_prime (by decide : Nat.Prime 3) hp4 (by omega)).symm.pow_right 2).mul_right
            (coprime_of_lt_prime (by decide : Nat.Prime 5) hp4 (by omega)).symm).mul_right
            ((coprime_of_lt_prime (by decide : Nat.Prime 17) hp4 h34).symm.pow_right e3) |>
            fun h => by simpa only [show 3 ^ 2 * 5 = 45 by decide] using h)
          (by have := Nat.one_le_pow e3 17 (by decide); omega)
          hMlt (by omega) (by omega) hcrsp4_u (by rw [heq0]; exact hcov_e3)
      have hdense_c4 : ∀ x, 1 ≤ x → x ≤ 3 ^ 2 * 5 ^ 1 * 17 ^ e3 * p4 ^ e4 →
          ∃ d, d ∣ 3 ^ 2 * 5 ^ 1 * 17 ^ e3 * p4 ^ e4 ∧ d ≤ x ∧ x ≤ 4 * d := by
        have heq : 3 ^ 2 * 5 ^ 1 * 17 ^ e3 * p4 ^ e4 = b * (17 ^ (e3 - 1) * p4 ^ (e4 - 1)) := by
          have h1 : 17 ^ e3 = 17 * 17 ^ (e3 - 1) := by cases e3 with | zero => omega | succ j => simp [pow_succ']
          have h2 : p4 ^ e4 = p4 * p4 ^ (e4 - 1) := by cases e4 with | zero => omega | succ j => simp [pow_succ']
          rw [hb_eq, h1, h2]; ring
        rw [heq]
        have hb_eq' : b = 765 * p4 := by rw [hb_eq]; ring
        refine dense_divisors_mul_gen (by rw [hb_eq']; have := hp4.pos; omega) (by decide)
          (Nat.mul_pos (pow_pos (by decide) _) (pow_pos hp4.pos _)) ?_ hdense0
        intro q hq
        have hq' := Nat.mem_primeFactors.mp hq
        rcases hq'.1.dvd_mul.mp hq'.2.1 with hq1 | hq2
        · have := (Nat.prime_dvd_prime_iff_eq hq'.1 (by decide)).mp (hq'.1.dvd_of_dvd_pow hq1)
          rw [hb_eq']; have := hp4.pos; omega
        · have := (Nat.prime_dvd_prime_iff_eq hq'.1 hp4).mp (hq'.1.dvd_of_dvd_pow hq2)
          rw [hb_eq']; have := hp4.pos; omega
      exact solve_from_c4_partB hn21 ha hdef hp3 hp4 hp5 hp6 h34 h45 h56 le_rfl le_rfl he3 he4 he5 he6
        hp3_in12 hn hA1 (by decide) hMlt (by decide) hcov_c4 hdense_c4 hd3_m hdeltaM
    rcases hp4_cases with rfl | rfl | rfl | rfl
    · have hsp : ∑ d ∈ (14535 : ℕ).properDivisors, d = 13545 := by
        rw [sp_of_four (b := 14535) (p1 := 3) (e1 := 2) (p2 := 5) (e2 := 1) (p3 := 17) (e3 := 1) (p4 := 19) (e4 := 1)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)]; norm_num [powerSum]
      exact hrun17 14535 6 30 (by norm_num) base_9_5_17_19 crs_765_19 (by omega) (by decide)
    · have hsp : ∑ d ∈ (17595 : ℕ).properDivisors, d = 16101 := by
        rw [sp_of_four (b := 17595) (p1 := 3) (e1 := 2) (p2 := 5) (e2 := 1) (p3 := 17) (e3 := 1) (p4 := 23) (e4 := 1)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)]; norm_num [powerSum]
      exact hrun17 17595 6 34 (by norm_num) base_9_5_17_23 crs_765_23 (by omega) (by decide)
    · have hsp : ∑ d ∈ (22185 : ℕ).properDivisors, d = 19935 := by
        rw [sp_of_four (b := 22185) (p1 := 3) (e1 := 2) (p2 := 5) (e2 := 1) (p3 := 17) (e3 := 1) (p4 := 29) (e4 := 1)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)]; norm_num [powerSum]
      exact hrun17 22185 7 40 (by norm_num) base_9_5_17_29 crs_765_29 (by omega) (by decide)
    · have hsp : ∑ d ∈ (23715 : ℕ).properDivisors, d = 21213 := by
        rw [sp_of_four (b := 23715) (p1 := 3) (e1 := 2) (p2 := 5) (e2 := 1) (p3 := 17) (e3 := 1) (p4 := 31) (e4 := 1)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)]; norm_num [powerSum]
      exact hrun17 23715 7 42 (by norm_num) base_9_5_17_31 crs_765_31 (by omega) (by decide)
  · -- p3 = 19: e3 = 1 -> base 855; e3 >= 2 -> base 16245
    have hp4_lt : p4 < 34 := p4_ceil_bound_H2 ha hp3 hp4 hp5 hp6 (by decide) h34 h45 h56 hn hfrac (by decide) (by decide) (by decide)
    have hdeltaM : (∑ d ∈ n.divisors, d) - 2 * n ∉ ([2, 7, 11, 26, 41, 56] : List ℕ) := by
      intro hmem; have hmod := Nat.mod_eq_zero_of_dvd h3_delta
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; omega
    by_cases he3_1 : e3 = 1
    · subst he3_1
      have hcard : (855 : ℕ).divisors.card = 12 :=
        card_divisors_of_three (b := 855) (p1 := 3) (e1 := 2) (p2 := 5) (e2 := 1) (p3 := 19) (e3 := 1)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hA1, hMlt, hdense0, hcov0⟩ := checkBaseDivList_sound (by decide) hcard base_9_5_19
      have hsp0 : ∑ d ∈ (855 : ℕ).properDivisors, d = 705 := by
        rw [sp_of_three (b := 855) (p1 := 3) (e1 := 2) (p2 := 5) (e2 := 1) (p3 := 19) (e3 := 1)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; decide
      have heq855 : 3 ^ 2 * 5 ^ 1 * 19 ^ 1 = 855 := by decide
      have hdense4 : ∀ x, 1 ≤ x → x ≤ 3 ^ 2 * 5 ^ 1 * 19 ^ 1 →
          ∃ d, d ∣ 3 ^ 2 * 5 ^ 1 * 19 ^ 1 ∧ d ≤ x ∧ x ≤ 4 * d := fun x hx1 hxm => by
        rw [heq855] at hxm ⊢; obtain ⟨d, hd, h1, h2⟩ := hdense0 x hx1 hxm; exact ⟨d, hd, h1, by omega⟩
      exact solve_from_c3_partB hn21 ha hdef hp3 hp4 hp5 hp6 h34 h45 h56 le_rfl le_rfl le_rfl he4 he5 he6
        hp3_in12 hn hA1 (by decide) hMlt (by decide) (by rw [heq855, hsp0]; decide)
        (by rw [heq855, hsp0]; omega) (by rw [heq855]; exact hcov0) hdense4 hd3_m hdeltaM
    · have he3_2 : 2 ≤ e3 := by omega
      have hcard : (16245 : ℕ).divisors.card = 18 :=
        card_divisors_of_three (b := 16245) (p1 := 3) (e1 := 2) (p2 := 5) (e2 := 1) (p3 := 19) (e3 := 2)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
      obtain ⟨hA1, hMlt, hdense0, hcov0⟩ := checkBaseDivList_sound (by decide) hcard base_9_5_361
      have hsp0 : ∑ d ∈ (16245 : ℕ).properDivisors, d = 13473 := by
        rw [sp_of_three (b := 16245) (p1 := 3) (e1 := 2) (p2 := 5) (e2 := 1) (p3 := 19) (e3 := 2)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)]; norm_num [powerSum]
      have hcrs := checkCRS_sound (by decide : (45 : ℕ) ≠ 0) (by decide : 0 < 19) crs_45_19
      have hcov_c3 : ∀ k, k ≤ (∑ d ∈ (3 ^ 2 * 5 ^ 1 * 19 ^ e3).properDivisors, d) - 57 →
          k ∉ ([2, 7, 11, 26, 41, 56] : List ℕ) →
          IsSubsetSum (3 ^ 2 * 5 ^ 1 * 19 ^ e3).properDivisors k := by
        have heq : 3 ^ 2 * 5 ^ 1 * 19 ^ e3 = 19 ^ e3 * 45 := by ring
        rw [heq]
        exact properDivisors_covers_crs_pow (q := 19) (e0 := 2) (u := 45) (A := 57) (R := 45)
          (M := [2, 7, 11, 26, 41, 56]) (by decide) (by decide) (by decide) he3_2 (by decide) (by decide) hMlt
          (by rw [show 19 ^ 2 * 45 = 16245 by norm_num, hsp0]; decide)
          (by rw [show 19 ^ 2 * 45 = 16245 by norm_num, hsp0]; decide) hcrs
          (by rw [show 19 ^ 2 * 45 = 16245 by norm_num]; exact hcov0)
      have hdense_c3 : ∀ x, 1 ≤ x → x ≤ 3 ^ 2 * 5 ^ 1 * 19 ^ e3 →
          ∃ d, d ∣ 3 ^ 2 * 5 ^ 1 * 19 ^ e3 ∧ d ≤ x ∧ x ≤ 4 * d := by
        have heq : 3 ^ 2 * 5 ^ 1 * 19 ^ e3 = 16245 * 19 ^ (e3 - 2) := by
          have h1 : 19 ^ e3 = 19 ^ 2 * 19 ^ (e3 - 2) := by rw [← pow_add, Nat.add_sub_of_le he3_2]
          rw [h1]; ring
        rw [heq]
        exact dense_prime_pow_step (c := 16245) (p := 19) (e := e3 - 2) (R0 := 3) (by decide) (by decide) (by decide) (by decide) hdense0
      have hsp3_mono : 13473 ≤ ∑ d ∈ (3 ^ 2 * 5 ^ 1 * 19 ^ e3).properDivisors, d := by
        have heq : 3 ^ 2 * 5 ^ 1 * 19 ^ e3 = 16245 * 19 ^ (e3 - 2) := by
          have h1 : 19 ^ e3 = 19 ^ 2 * 19 ^ (e3 - 2) := by rw [← pow_add, Nat.add_sub_of_le he3_2]
          rw [h1]; ring
        rw [heq, ← hsp0]; exact sum_properDivisors_mono_mul (by decide) (Nat.one_le_pow _ _ (by decide))
      exact solve_from_c3_partB hn21 ha hdef hp3 hp4 hp5 hp6 h34 h45 h56 le_rfl le_rfl he3 he4 he5 he6
        hp3_in12 hn hA1 (by decide) hMlt (by decide) (by omega) (by omega) hcov_c3 hdense_c3 hd3_m hdeltaM

/- Part B4: e1 = 2, e2 >= 2, p3 in [11, 13, 17, 19, 23, 29, 31] -/
set_option maxHeartbeats 1200000 in
private lemma solve_B_2_ge2 {n p3 p4 p5 p6 e2 e3 e4 e5 e6 : ℕ}
    (hn21 : n < 10 ^ 21) (ha : n.Abundant) (hdef : ∀ d ∈ n.properDivisors, d.Deficient)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (he2 : 2 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hp3_in : p3 ∈ [11, 13, 17, 19, 23, 29, 31])
    (hn : n = 3 ^ 2 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6)
    (hd3_m : 3 ≤ 2 * (3 ^ 2 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) -
      ∑ d ∈ (3 ^ 2 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5).divisors, d)
    (hdeltaM35 : (∑ d ∈ n.divisors, d) - 2 * n ∉ M35) :
    n.Pseudoperfect := by
  have hp3_in12 : p3 ∈ [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp3_in ⊢
    rcases hp3_in with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
  have hcrs5 := checkCRS_sound (by decide : (9 : ℕ) ≠ 0) (by decide : 0 < 5) crs_9_5
  have hfrac : powerSum 3 2 * powerSum 5 e2 * powerSum p3 e3 * (9 * 4 * (p3 - 1)) ≤
      (13 * 5 * p3) * (3 ^ 2 * 5 ^ e2 * p3 ^ e3) := by
    have h2 := powerSum_step_le_ceil (p := 5) (b := 5) (e := e2) (by decide) le_rfl
    have h3 := powerSum_step_le_ceil (p := p3) (b := p3) (e := e3) hp3.two_le le_rfl
    rw [show powerSum 3 2 = 13 by decide]
    have hprod := Nat.mul_le_mul h2 h3
    linarith
  have hrun : ∀ (b k A Rp3 b4 : ℕ) (M : List ℕ),
      b = 3 ^ 2 * 5 ^ 2 * p3 ^ 1 → A ≤ 68 →
      checkBaseDivList b 18 k A M (divList3 3 2 5 2 p3 1) = true →
      checkCRS 225 Rp3 p3 (divList3 3 2 5 2 1 0) = true →
      (∀ t ∈ M, 2 ≤ t ∧ t - 1 ∉ M ∧ t - 2 ∉ M) →
      (∑ d ∈ n.divisors, d) - 2 * n ∉ M →
      12 + 5 * A ≤ (∑ d ∈ b.properDivisors, d) - A + 1 →
      Rp3 + p3 * A ≤ (∑ d ∈ b.properDivisors, d) - A + 1 →
      3 * A ≤ ∑ d ∈ b.properDivisors, d →
      440 ≤ ∑ d ∈ b.properDivisors, d →
      2 * b4 ≤ (∑ d ∈ b.properDivisors, d) - 2 * A + 1 →
      2 ≤ b4 →
      13 * 5 * p3 * b4 * (b4 + 2) * (b4 + 4) ≤ 2 * (9 * 4 * (p3 - 1)) * (b4 - 1) * (b4 + 1) * (b4 + 3) →
      n.Pseudoperfect := by
    intro b k A Rp3 b4 M hb_eq hA68 hbase_chk hcrs_chk hMgap hdeltaM hsp1 hsp2 h3A h440 hb4_sp hb4_2 hfail
    have hp3_11 : 11 ≤ p3 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp3_in
      rcases hp3_in with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hp3_53 : p3 ≤ 53 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp3_in
      rcases hp3_in with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hcard : b.divisors.card = 18 :=
      card_divisors_of_three (by decide) (by decide) hp3 (by decide) (by omega) hb_eq
    obtain ⟨hA1, hMlt, hdense0, hcov0⟩ := checkBaseDivList_sound (by rw [hb_eq]; positivity) hcard hbase_chk
    have hcrsp := checkCRS_sound (by decide : (225 : ℕ) ≠ 0) hp3.pos hcrs_chk
    rw [hb_eq] at hdense0 hcov0 hsp1 hsp2 h3A h440 hb4_sp
    obtain ⟨hcov_c3, hdense_c3⟩ := scale_c3_5_p3 hp3 hp3_11 hp3_53 he2 he3 hMlt hsp1 hsp2 h3A
      hcrs5 hcrsp hcov0 hdense0
    have hp4_lt : p4 < b4 := p4_ceil_bound_H2 ha hp3 hp4 hp5 hp6 (by omega) h34 h45 h56 hn
      hfrac (by omega) hb4_2 hfail
    have hsp3_mono : ∑ d ∈ (3 ^ 2 * 5 ^ 2 * p3 ^ 1).properDivisors, d ≤
        ∑ d ∈ (3 ^ 2 * 5 ^ e2 * p3 ^ e3).properDivisors, d := by
      have heq : 3 ^ 2 * 5 ^ e2 * p3 ^ e3 = (3 ^ 2 * 5 ^ 2 * p3 ^ 1) * (5 ^ (e2 - 2) * p3 ^ (e3 - 1)) := by
        have h2 : 5 ^ e2 = 5 ^ 2 * 5 ^ (e2 - 2) := by rw [← pow_add, Nat.add_sub_of_le he2]
        have h3 : p3 ^ e3 = p3 ^ 1 * p3 ^ (e3 - 1) := by rw [← pow_add, Nat.add_sub_of_le he3]
        rw [h2, h3]; ring
      rw [heq]
      exact sum_properDivisors_mono_mul (by positivity) (Nat.mul_pos (pow_pos (by decide) _) (pow_pos hp3.pos _))
    exact solve_from_c3_partB hn21 ha hdef hp3 hp4 hp5 hp6 h34 h45 h56 le_rfl (by omega) he3 he4 he5 he6
      hp3_in12 hn hA1 hA68 hMlt hMgap (by omega) (by omega) hcov_c3 hdense_c3 hd3_m hdeltaM
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp3_in
  rcases hp3_in with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hsp : ∑ d ∈ (2475 : ℕ).properDivisors, d = 2361 := by
      rw [sp_of_three (b := 2475) (p1 := 3) (e1 := 2) (p2 := 5) (e2 := 2) (p3 := 11) (e3 := 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; decide
    exact hrun 2475 8 23 18 432 [2, 7, 22] (by decide) (by decide) base_9_25_11 crs_225_11 (by decide)
      (fun h => hdeltaM35 (by simp only [M35, List.mem_cons, List.not_mem_nil, or_false] at h ⊢; omega))
      (by rw [hsp]; decide) (by rw [hsp]; decide) (by rw [hsp]; decide) (by rw [hsp]; decide)
      (by rw [hsp]; decide) (by decide) (by decide)
  · have hsp : ∑ d ∈ (2925 : ℕ).properDivisors, d = 2717 := by
      rw [sp_of_three (b := 2925) (p1 := 3) (e1 := 2) (p2 := 5) (e2 := 2) (p3 := 13) (e3 := 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; decide
    exact hrun 2925 7 12 24 136 [2, 7, 11] (by decide) (by decide) base_9_25_13 crs_225_13 (by decide)
      (fun h => hdeltaM35 (by simp only [M35, List.mem_cons, List.not_mem_nil, or_false] at h ⊢; omega))
      (by rw [hsp]; decide) (by rw [hsp]; decide) (by rw [hsp]; decide) (by rw [hsp]; decide)
      (by rw [hsp]; decide) (by decide) (by decide)
  · have hsp : ∑ d ∈ (3825 : ℕ).properDivisors, d = 3429 := by
      rw [sp_of_three (b := 3825) (p1 := 3) (e1 := 2) (p2 := 5) (e2 := 2) (p3 := 17) (e3 := 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; decide
    exact hrun 3825 6 12 28 72 [2, 7, 11] (by decide) (by decide) base_9_25_17 crs_225_17 (by decide)
      (fun h => hdeltaM35 (by simp only [M35, List.mem_cons, List.not_mem_nil, or_false] at h ⊢; omega))
      (by rw [hsp]; decide) (by rw [hsp]; decide) (by rw [hsp]; decide) (by rw [hsp]; decide)
      (by rw [hsp]; decide) (by decide) (by decide)
  · have hsp : ∑ d ∈ (4275 : ℕ).properDivisors, d = 3785 := by
      rw [sp_of_three (b := 4275) (p1 := 3) (e1 := 2) (p2 := 5) (e2 := 2) (p3 := 19) (e3 := 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; decide
    exact hrun 4275 7 12 30 62 [2, 7, 11] (by decide) (by decide) base_9_25_19 crs_225_19 (by decide)
      (fun h => hdeltaM35 (by simp only [M35, List.mem_cons, List.not_mem_nil, or_false] at h ⊢; omega))
      (by rw [hsp]; decide) (by rw [hsp]; decide) (by rw [hsp]; decide) (by rw [hsp]; decide)
      (by rw [hsp]; decide) (by decide) (by decide)
  · have hsp : ∑ d ∈ (5175 : ℕ).properDivisors, d = 4497 := by
      rw [sp_of_three (b := 5175) (p1 := 3) (e1 := 2) (p2 := 5) (e2 := 2) (p3 := 23) (e3 := 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; decide
    exact hrun 5175 8 23 45 52 [2, 7, 11, 22] (by decide) (by decide) base_9_25_23 crs_225_23 (by decide)
      (fun h => hdeltaM35 (by simp only [M35, List.mem_cons, List.not_mem_nil, or_false] at h ⊢; omega))
      (by rw [hsp]; decide) (by rw [hsp]; decide) (by rw [hsp]; decide) (by rw [hsp]; decide)
      (by rw [hsp]; decide) (by decide) (by decide)
  · -- p3 = 29: if p4 = 31 use 9*25*29*31 (M = [2, 7, 11, 22]); else p4 in {37, 41}, use 9*25*29 + p29_delta_ne_36!
    by_cases hp4_31 : p4 = 31
    · subst hp4_31
      have hcard : (202275 : ℕ).divisors.card = 36 :=
        card_divisors_of_four (b := 202275) (p1 := 3) (e1 := 2) (p2 := 5) (e2 := 2)
          (p3 := 29) (e3 := 1) (p4 := 31) (e4 := 1)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
      obtain ⟨hA1, hMlt, hdense0, hcov0⟩ := checkBaseDivList_sound (by decide) hcard base_9_25_29_31
      have hsp0 : ∑ d ∈ (202275 : ℕ).properDivisors, d = 184605 := by
        rw [sp_of_four (b := 202275) (p1 := 3) (e1 := 2) (p2 := 5) (e2 := 2)
          (p3 := 29) (e3 := 1) (p4 := 31) (e4 := 1)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)]
        norm_num [powerSum]
      have hcrs5_u := crs_mono_dvd (u := 9) (v := 9 * 29 * 31)
        ⟨29 * 31, by ring⟩ (by decide) hcrs5
      have hcov_e2 : ∀ k, k ≤ (∑ d ∈ (5 ^ e2 * (9 * 29 * 31)).properDivisors, d) - 23 →
          k ∉ ([2, 7, 11, 22] : List ℕ) → IsSubsetSum (5 ^ e2 * (9 * 29 * 31)).properDivisors k := by
        have heq0 : 5 ^ 2 * (9 * 29 * 31) = 202275 := by norm_num
        exact properDivisors_covers_crs_pow (q := 5) (e0 := 2) (u := 9 * 29 * 31) (A := 23) (R := 12)
          (M := [2, 7, 11, 22]) (by decide) (by decide) (by decide) he2 (by decide) (by decide) hMlt
          (by rw [heq0, hsp0]; decide) (by rw [heq0, hsp0]; decide) hcrs5_u (by rw [heq0]; exact hcov0)
      have hcrs29 := checkCRS_sound (by decide : (225 : ℕ) ≠ 0) (by decide : 0 < 29) crs_225_29
      have hcrs29_u := crs_mono_dvd (u := 225) (v := 9 * 5 ^ e2 * 31)
        (by have h2 : 5 ^ e2 = 5 ^ 2 * 5 ^ (e2 - 2) := by rw [← pow_add, Nat.add_sub_of_le he2]
            exact ⟨5 ^ (e2 - 2) * 31, by rw [h2]; ring⟩)
        (by positivity) hcrs29
      have hsp_e2_ge : 184605 ≤ ∑ d ∈ (29 ^ 1 * (9 * 5 ^ e2 * 31)).properDivisors, d := by
        have heq : 29 ^ 1 * (9 * 5 ^ e2 * 31) = 202275 * 5 ^ (e2 - 2) := by
          have h2 : 5 ^ e2 = 5 ^ 2 * 5 ^ (e2 - 2) := by rw [← pow_add, Nat.add_sub_of_le he2]
          rw [h2]; ring
        rw [heq, ← hsp0]; exact sum_properDivisors_mono_mul (by decide) (Nat.one_le_pow _ _ (by decide))
      have hcov_e3 : ∀ k, k ≤ (∑ d ∈ (29 ^ e3 * (9 * 5 ^ e2 * 31)).properDivisors, d) - 23 →
          k ∉ ([2, 7, 11, 22] : List ℕ) → IsSubsetSum (29 ^ e3 * (9 * 5 ^ e2 * 31)).properDivisors k := by
        have heq0 : 29 ^ 1 * (9 * 5 ^ e2 * 31) = 5 ^ e2 * (9 * 29 * 31) := by ring
        exact properDivisors_covers_crs_pow (q := 29) (e0 := 1) (u := 9 * 5 ^ e2 * 31) (A := 23) (R := 65)
          (M := [2, 7, 11, 22]) (by decide) (by decide) le_rfl he3
          (((by decide : (29 : ℕ).Coprime 9).mul_right ((by decide : (29 : ℕ).Coprime 5).pow_right e2)).mul_right (by decide))
          (by have := Nat.one_le_pow e2 5 (by decide); omega)
          hMlt (by omega) (by omega) hcrs29_u (by rw [heq0]; exact hcov_e2)
      have hcrs31 := checkCRS_sound (by decide : (225 : ℕ) ≠ 0) (by decide : 0 < 31) crs_225_31
      have hcrs31_u := crs_mono_dvd (u := 225) (v := 9 * 5 ^ e2 * 29 ^ e3)
        (by have h2 : 5 ^ e2 = 5 ^ 2 * 5 ^ (e2 - 2) := by rw [← pow_add, Nat.add_sub_of_le he2]
            exact ⟨5 ^ (e2 - 2) * 29 ^ e3, by rw [h2]; ring⟩)
        (by positivity) hcrs31
      have hsp_e3_ge : 184605 ≤ ∑ d ∈ (31 ^ 1 * (9 * 5 ^ e2 * 29 ^ e3)).properDivisors, d := by
        have heq : 31 ^ 1 * (9 * 5 ^ e2 * 29 ^ e3) = 202275 * (5 ^ (e2 - 2) * 29 ^ (e3 - 1)) := by
          have h2 : 5 ^ e2 = 5 ^ 2 * 5 ^ (e2 - 2) := by rw [← pow_add, Nat.add_sub_of_le he2]
          have h3 : 29 ^ e3 = 29 * 29 ^ (e3 - 1) := by cases e3 with | zero => omega | succ j => simp [pow_succ']
          rw [h2, h3]; ring
        rw [heq, ← hsp0]
        exact sum_properDivisors_mono_mul (by decide) (Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _))
      have hcov_c4 : ∀ k, k ≤ (∑ d ∈ (3 ^ 2 * 5 ^ e2 * 29 ^ e3 * 31 ^ e4).properDivisors, d) - 23 →
          k ∉ ([2, 7, 11, 22] : List ℕ) → IsSubsetSum (3 ^ 2 * 5 ^ e2 * 29 ^ e3 * 31 ^ e4).properDivisors k := by
        have heq : 3 ^ 2 * 5 ^ e2 * 29 ^ e3 * 31 ^ e4 = 31 ^ e4 * (9 * 5 ^ e2 * 29 ^ e3) := by ring
        have heq0 : 31 ^ 1 * (9 * 5 ^ e2 * 29 ^ e3) = 29 ^ e3 * (9 * 5 ^ e2 * 31) := by ring
        rw [heq]
        exact properDivisors_covers_crs_pow (q := 31) (e0 := 1) (u := 9 * 5 ^ e2 * 29 ^ e3) (A := 23) (R := 53)
          (M := [2, 7, 11, 22]) (by decide) (by decide) le_rfl he4
          (((by decide : (31 : ℕ).Coprime 9).mul_right ((by decide : (31 : ℕ).Coprime 5).pow_right e2)).mul_right
            ((by decide : (31 : ℕ).Coprime 29).pow_right e3))
          (by have := Nat.one_le_pow e2 5 (by decide); have := Nat.one_le_pow e3 29 (by decide); nlinarith)
          hMlt (by omega) (by omega) hcrs31_u (by rw [heq0]; exact hcov_e3)
      have hdense_c4 : ∀ x, 1 ≤ x → x ≤ 3 ^ 2 * 5 ^ e2 * 29 ^ e3 * 31 ^ e4 →
          ∃ d, d ∣ 3 ^ 2 * 5 ^ e2 * 29 ^ e3 * 31 ^ e4 ∧ d ≤ x ∧ x ≤ 4 * d := by
        have heq : 3 ^ 2 * 5 ^ e2 * 29 ^ e3 * 31 ^ e4 = 202275 * (5 ^ (e2 - 2) * 29 ^ (e3 - 1) * 31 ^ (e4 - 1)) := by
          have h2 : 5 ^ e2 = 5 ^ 2 * 5 ^ (e2 - 2) := by rw [← pow_add, Nat.add_sub_of_le he2]
          have h3 : 29 ^ e3 = 29 * 29 ^ (e3 - 1) := by cases e3 with | zero => omega | succ j => simp [pow_succ']
          have h4 : 31 ^ e4 = 31 * 31 ^ (e4 - 1) := by cases e4 with | zero => omega | succ j => simp [pow_succ']
          rw [h2, h3, h4]; ring
        rw [heq]
        refine dense_divisors_mul_gen (by decide) (by decide)
          (Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _)) (pow_pos (by decide) _))
          ?_ hdense0
        intro q hq
        have hq' := Nat.mem_primeFactors.mp hq
        rcases hq'.1.dvd_mul.mp hq'.2.1 with hq12 | hq3
        · rcases hq'.1.dvd_mul.mp hq12 with hq1 | hq2
          · have := (Nat.prime_dvd_prime_iff_eq hq'.1 (by decide)).mp (hq'.1.dvd_of_dvd_pow hq1); omega
          · have := (Nat.prime_dvd_prime_iff_eq hq'.1 (by decide)).mp (hq'.1.dvd_of_dvd_pow hq2); omega
        · have := (Nat.prime_dvd_prime_iff_eq hq'.1 (by decide)).mp (hq'.1.dvd_of_dvd_pow hq3); omega
      have hdeltaM : (∑ d ∈ n.divisors, d) - 2 * n ∉ ([2, 7, 11, 22] : List ℕ) := fun h =>
        hdeltaM35 (by simp only [M35, List.mem_cons, List.not_mem_nil, or_false] at h ⊢; omega)
      exact solve_from_c4_partB hn21 ha hdef hp3 hp4 hp5 hp6 h34 h45 h56 le_rfl (by omega) he3 he4 he5 he6
        hp3_in12 hn hA1 (by decide) hMlt (by decide) hcov_c4 hdense_c4 hd3_m hdeltaM
    · -- p4 != 31: must have p4 in {37, 41} and (p4, p5) in {(37,41),(37,43),(37,47),(41,43)}!
      have hp4_lt47 : p4 < 47 := p4_ceil_bound_H2 ha hp3 hp4 hp5 hp6 (by decide) h34 h45 h56 hn hfrac (by decide) (by decide) (by decide)
      have hp4_ne43 : p4 ≠ 43 := by
        intro h43; subst h43
        have hp5_47 : 47 ≤ p5 := next_prime_ge 44 47 hp5 (by omega) (by decide)
        have hp6_53 : 53 ≤ p6 := next_prime_ge 48 53 hp6 (by omega) (by decide)
        set c3 := 3 ^ 2 * 5 ^ e2 * 29 ^ e3
        have hcop_t : c3.Coprime (43 ^ e4 * p5 ^ e5 * p6 ^ e6) := by
          have hf : ∀ q e, q.Prime → 29 < q → c3.Coprime (q ^ e) := fun q e hq hlt =>
            (((coprime_of_lt_prime (by decide) hq (by omega)).pow_left _).mul_left
              ((coprime_of_lt_prime (by decide) hq (by omega)).pow_left _)).mul_left
              ((coprime_of_lt_prime (by decide) hq hlt).pow_left _) |>.pow_right e
          exact ((hf 43 e4 (by decide) (by decide)).mul_right (hf p5 e5 hp5 (by omega))).mul_right (hf p6 e6 hp6 (by omega))
        have hs3 : ∑ d ∈ c3.divisors, d = powerSum 3 2 * powerSum 5 e2 * powerSum 29 e3 :=
          sigma_eq_prod_three (by decide) (by decide) (by decide) (by decide) (by decide) rfl
        have hceil := ceil_bound_c3_tail ha (by decide) hp5 hp6 h45 h56 hcop_t hs3
          (by rw [hn]; dsimp only [c3]; ring) (by decide : 2 ≤ 43) le_rfl (by decide : 2 ≤ 47) hp5_47 (by decide : 2 ≤ 53) hp6_53
        nlinarith
      have hp4_37_41 : p4 = 37 ∨ p4 = 41 := by
        have : 30 ≤ p4 := by omega
        interval_cases p4
        all_goals first | (left; rfl) | (right; rfl) | (exfalso; exact absurd hp4 (by decide)) | (exfalso; omega)
      have hp45 : (p4 = 37 ∧ (p5 = 41 ∨ p5 = 43 ∨ p5 = 47)) ∨ (p4 = 41 ∧ p5 = 43) := by
        set c4 := 3 ^ 2 * 5 ^ e2 * 29 ^ e3 * p4 ^ e4
        have hcop_t : c4.Coprime (p5 ^ e5 * p6 ^ e6) := by
          have hf : ∀ q e, q.Prime → p4 < q → c4.Coprime (q ^ e) := fun q e hq hlt =>
            ((((coprime_of_lt_prime (by decide) hq (by omega)).pow_left _).mul_left
              ((coprime_of_lt_prime (by decide) hq (by omega)).pow_left _)).mul_left
              ((coprime_of_lt_prime (by decide) hq (by omega)).pow_left _)).mul_left
              ((coprime_of_lt_prime hp4 hq hlt).pow_left _) |>.pow_right e
          exact (hf p5 e5 hp5 h45).mul_right (hf p6 e6 hp6 (by omega))
        have hs4 : ∑ d ∈ c4.divisors, d = powerSum 3 2 * powerSum 5 e2 * powerSum 29 e3 * powerSum p4 e4 :=
          sigma_eq_prod_four (by decide) (by decide) (by decide) hp4 (by decide) (by decide) h34 rfl
        have hfrac4 : powerSum 3 2 * powerSum 5 e2 * powerSum 29 e3 * powerSum p4 e4 * (9 * 4 * 28 * (p4 - 1)) ≤
            (13 * 5 * 29 * p4) * c4 := by
          have h2 := powerSum_step_le_ceil (p := 5) (b := 5) (e := e2) (by decide) le_rfl
          have h3 := powerSum_step_le_ceil (p := 29) (b := 29) (e := e3) (by decide) le_rfl
          have h4 := powerSum_step_le_ceil (p := p4) (b := p4) (e := e4) hp4.two_le le_rfl
          rw [show powerSum 3 2 = 13 by decide]
          have hprod := Nat.mul_le_mul (Nat.mul_le_mul h2 h3) h4
          dsimp only [c4]; linarith
        rcases hp4_37_41 with rfl | rfl
        · left; refine ⟨rfl, ?_⟩
          have hp5_lt53 : p5 < 53 := by
            by_contra! h53
            have hceil := ceil_bound_c4_tail ha hp5 hp6 h56 hcop_t hs4 (by rw [hn]; dsimp only [c4]; ring)
              (by decide : 2 ≤ 53) h53 (by decide : 2 ≤ 55) (by have := odd_prime_step hp5 hp6 (by omega) h56; omega)
            nlinarith
          have : 38 ≤ p5 := by omega
          interval_cases p5
          all_goals first | (left; rfl) | (right; left; rfl) | (right; right; rfl) | (exfalso; exact absurd hp5 (by decide))
        · right; refine ⟨rfl, ?_⟩
          have hp5_lt47 : p5 < 47 := by
            by_contra! h47
            have hceil := ceil_bound_c4_tail ha hp5 hp6 h56 hcop_t hs4 (by rw [hn]; dsimp only [c4]; ring)
              (by decide : 2 ≤ 47) h47 (by decide : 2 ≤ 49) (by have := odd_prime_step hp5 hp6 (by omega) h56; omega)
            nlinarith
          have : 42 ≤ p5 := by omega
          interval_cases p5
          all_goals first | rfl | (exfalso; exact absurd hp5 (by decide))
      have hm_def : (3 ^ 2 * 5 ^ e2 * 29 ^ e3 * p4 ^ e4 * p5 ^ e5).Deficient :=
        proper_divisor_deficient hdef (by rw [hn]; exact ⟨p6 ^ e6, rfl⟩)
          (by rw [hn]; have := hp4.pos; have := hp5.pos
              exact lt_mul_of_one_lt_right (by positivity) (one_lt_pow₀ hp6.one_lt (by omega)))
      have hne36 := p29_delta_ne_36 hn21 ha hp4 hp5 hp6 h45 h56 he2 he3 he4 he5 he6 hp45 hn hm_def
      have hdeltaM : (∑ d ∈ n.divisors, d) - 2 * n ∉ ([2, 7, 11, 22, 36] : List ℕ) := by
        intro hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h | h | h | h | h
        · exact hdeltaM35 (by simp [M35, h])
        · exact hdeltaM35 (by simp [M35, h])
        · exact hdeltaM35 (by simp [M35, h])
        · exact hdeltaM35 (by simp [M35, h])
        · exact hne36 h
      have hsp : ∑ d ∈ (6525 : ℕ).properDivisors, d = 5565 := by
        rw [sp_of_three (b := 6525) (p1 := 3) (e1 := 2) (p2 := 5) (e2 := 2) (p3 := 29) (e3 := 1)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; decide
      exact hrun 6525 9 37 65 47 [2, 7, 11, 22, 36] (by decide) (by decide) base_9_25_29 crs_225_29 (by decide)
        hdeltaM (by rw [hsp]; decide) (by rw [hsp]; decide) (by rw [hsp]; decide) (by rw [hsp]; decide)
        (by rw [hsp]; decide) (by decide) (by decide)
  · have hsp : ∑ d ∈ (6975 : ℕ).properDivisors, d = 5921 := by
      rw [sp_of_three (b := 6975) (p1 := 3) (e1 := 2) (p2 := 5) (e2 := 2) (p3 := 31) (e3 := 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; decide
    exact hrun 6975 10 68 53 44 [2, 7, 11, 22, 67] (by decide) (by decide) base_9_25_31 crs_225_31 (by decide)
      hdeltaM35 (by rw [hsp]; decide) (by rw [hsp]; decide) (by rw [hsp]; decide) (by rw [hsp]; decide)
      (by rw [hsp]; decide) (by decide) (by decide)

end OMA.OddWeirdSixH2

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1.H2 := by
  intro n hn21 ho ha hdef hcard he3 hd5 h7cond
  obtain ⟨p3, p4, p5, p6, e1, e2, e3, e4, e5, e6,
    hp3, hp4, hp5, hp6, h53, h34, h45, h56,
    he1, he2, he3', he4, he5, he6, he1_eq, hn, hp3_cases⟩ :=
    OMA.OddWeirdSixH2.extract_six_primes_H2 ho ha hcard he3 hd5
  rcases hp3_cases with rfl | hp3_in
  · exact OMA.OddWeirdSixH2.solve_partA ha hdef (by rw [he1_eq]; exact h7cond)
      hp4 hp5 hp6 (by omega) h45 h56 he2 he3' he4 he5 he6 hn
  · -- Part B: p3 in [11..53]
    have hp3_11 : 11 ≤ p3 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp3_in
      rcases hp3_in with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hdef_sub : ∀ d, d ∣ n → d < n → d.Deficient := fun d hd hlt =>
      hdef d (Nat.mem_properDivisors.mpr ⟨hd, hlt⟩)
    have hdef_c3 : (3 ^ e1 * 5 ^ e2 * p3 ^ e3).Deficient :=
      hdef_sub _ (by rw [hn]; exact ⟨p4 ^ e4 * p5 ^ e5 * p6 ^ e6, by ring⟩)
        (by rw [hn]
            have h1 : 1 < p4 ^ e4 * p5 ^ e5 * p6 ^ e6 :=
              Nat.one_lt_mul_iff.mpr ⟨Nat.mul_pos (pow_pos hp4.pos _) (pow_pos hp5.pos _), pow_pos hp6.pos _,
                Or.inr (one_lt_pow₀ hp6.one_lt (by omega))⟩
            rw [show 3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 =
              (3 ^ e1 * 5 ^ e2 * p3 ^ e3) * (p4 ^ e4 * p5 ^ e5 * p6 ^ e6) by ring]
            have := hp3.pos
            exact lt_mul_of_one_lt_right (by positivity) h1)
    have hdef_c4 : (3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4).Deficient :=
      hdef_sub _ (by rw [hn]; exact ⟨p5 ^ e5 * p6 ^ e6, by ring⟩)
        (by rw [hn]
            have h1 : 1 < p5 ^ e5 * p6 ^ e6 := Nat.one_lt_mul_iff.mpr
              ⟨pow_pos hp5.pos _, pow_pos hp6.pos _, Or.inl (one_lt_pow₀ hp5.one_lt (by omega))⟩
            rw [show 3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 =
              (3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4) * (p5 ^ e5 * p6 ^ e6) by ring]
            have := hp3.pos; have := hp4.pos
            exact lt_mul_of_one_lt_right (by positivity) h1)
    have hdef_m : (3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5).Deficient :=
      hdef_sub _ (by rw [hn]; exact ⟨p6 ^ e6, rfl⟩)
        (by rw [hn]; have := hp3.pos; have := hp4.pos; have := hp5.pos
            exact lt_mul_of_one_lt_right (by positivity) (one_lt_pow₀ hp6.one_lt (by omega)))
    have hdef_c3p4 : (3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4).Deficient :=
      hdef_sub _
        (by rw [hn]
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (Nat.mul_dvd_mul_left _ (dvd_pow_self p4 (by omega))) _) _)
        (by have hle : 3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4 ≤ 3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 :=
              Nat.mul_le_mul_left _ (le_self_pow₀ hp4.pos (by omega))
            have hlt : 3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 < n := by
              rw [hn]; have h1 : 1 < p5 ^ e5 * p6 ^ e6 := Nat.one_lt_mul_iff.mpr
                ⟨pow_pos hp5.pos _, pow_pos hp6.pos _, Or.inl (one_lt_pow₀ hp5.one_lt (by omega))⟩
              rw [show 3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 =
                (3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4) * (p5 ^ e5 * p6 ^ e6) by ring]
              have := hp3.pos; have := hp4.pos
              exact lt_mul_of_one_lt_right (by positivity) h1
            omega)
    have hdef_c4p5 : (3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5).Deficient :=
      hdef_sub _
        (by rw [hn]
            exact dvd_mul_of_dvd_left
              (Nat.mul_dvd_mul_left _ (dvd_pow_self p5 (by omega))) _)
        (by have hle : 3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ≤ 3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 :=
              Nat.mul_le_mul_left _ (le_self_pow₀ hp5.pos (by omega))
            have hlt : 3 ^ e1 * 5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 < n := by
              rw [hn]; have := hp3.pos; have := hp4.pos; have := hp5.pos
              exact lt_mul_of_one_lt_right (by positivity) (one_lt_pow₀ hp6.one_lt (by omega))
            omega)
    obtain ⟨hd3_m, hdeltaM35⟩ := OMA.OddWeirdSixH2.h2_check35_conseq hn21 ha hp3 hp4 hp5 hp6
      h34 h45 h56 he1 he2 he3' he4 he5 he6 hp3_in hn hdef_c3 hdef_c4 hdef_m hdef_c3p4 hdef_c4p5
    by_cases he1_3 : 3 ≤ e1
    · by_cases he2_2 : 2 ≤ e2
      · exact OMA.OddWeirdSixH2.solve_B_ge3_ge2 hn21 ha hdef hp3 hp4 hp5 hp6 h34 h45 h56
          he1_3 he2_2 he3' he4 he5 he6 hp3_in hn hd3_m hdeltaM35
      · have he2_1 : e2 = 1 := by omega
        subst he2_1
        have hp3_le31 : p3 ≤ 31 := by
          by_contra! hgt31
          have h37 : 37 ≤ p3 := OMA.OddWeirdSixH2.next_prime_ge 32 37 hp3 (by omega) (by decide)
          have h39 : 39 ≤ p4 := by have := OMA.OddWeirdSixH2.odd_prime_step hp3 hp4 (by omega) h34; omega
          have h41 : 41 ≤ p5 := by have := OMA.OddWeirdSixH2.odd_prime_step hp4 hp5 (by omega) h45; omega
          have h43 : 43 ≤ p6 := by have := OMA.OddWeirdSixH2.odd_prime_step hp5 hp6 (by omega) h56; omega
          have hgt := Nat.abundant_iff_sum_divisors.mp ha
          rw [OMA.OddWeirdSixH2.sigma_eq_prod_six (by decide) (by decide) hp3 hp4 hp5 hp6
            (by decide) h53 h34 h45 h56 hn, show OMA.OddWeirdSixH2.powerSum 5 1 = 6 by decide] at hgt
          have hc1 := OMA.OddWeirdSixH2.powerSum_step_le_ceil (p := 3) (b := 3) (e := e1) (by decide) le_rfl
          have hc3 := OMA.OddWeirdSixH2.powerSum_step_le_ceil (p := p3) (b := 37) (e := e3) (by decide) h37
          have hc4 := OMA.OddWeirdSixH2.powerSum_step_le_ceil (p := p4) (b := 39) (e := e4) (by decide) h39
          have hc5 := OMA.OddWeirdSixH2.powerSum_step_le_ceil (p := p5) (b := 41) (e := e5) (by decide) h41
          have hc6 := OMA.OddWeirdSixH2.powerSum_step_le_ceil (p := p6) (b := 43) (e := e6) (by decide) h43
          have hprod := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hc1 hc3) hc4) hc5) hc6
          have hm := Nat.mul_lt_mul_of_pos_right hgt (by norm_num : 0 < 2 * 36 * 38 * 40 * 42)
          have hL : 2 * n * (2 * 36 * 38 * 40 * 42) =
              (2 * 5 * 2 * 36 * 38 * 40 * 42) * (3 ^ e1 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) := by
            rw [hn]; ring
          have hR : OMA.OddWeirdSixH2.powerSum 3 e1 * 6 * OMA.OddWeirdSixH2.powerSum p3 e3 *
              OMA.OddWeirdSixH2.powerSum p4 e4 * OMA.OddWeirdSixH2.powerSum p5 e5 *
              OMA.OddWeirdSixH2.powerSum p6 e6 * (2 * 36 * 38 * 40 * 42) ≤
              (6 * 3 * 37 * 39 * 41 * 43) * (3 ^ e1 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) := by
            calc _ = 6 * (((((OMA.OddWeirdSixH2.powerSum 3 e1 * 2) * (OMA.OddWeirdSixH2.powerSum p3 e3 * 36)) *
                    (OMA.OddWeirdSixH2.powerSum p4 e4 * 38)) * (OMA.OddWeirdSixH2.powerSum p5 e5 * 40)) *
                    (OMA.OddWeirdSixH2.powerSum p6 e6 * 42)) := by ring
              _ ≤ 6 * (((((3 * 3 ^ e1) * (37 * p3 ^ e3)) * (39 * p4 ^ e4)) * (41 * p5 ^ e5)) * (43 * p6 ^ e6)) :=
                  Nat.mul_le_mul_left 6 hprod
              _ = _ := by ring
          have hm' : (2 * 5 * 2 * 36 * 38 * 40 * 42) * (3 ^ e1 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) <
              OMA.OddWeirdSixH2.powerSum 3 e1 * 6 * OMA.OddWeirdSixH2.powerSum p3 e3 *
              OMA.OddWeirdSixH2.powerSum p4 e4 * OMA.OddWeirdSixH2.powerSum p5 e5 *
              OMA.OddWeirdSixH2.powerSum p6 e6 * (2 * 36 * 38 * 40 * 42) := by
            rw [← hL]; exact hm
          have hlt := lt_of_lt_of_le hm' hR
          have := Nat.lt_of_mul_lt_mul_right hlt
          omega
        have hp3_7 : p3 ∈ [11, 13, 17, 19, 23, 29, 31] := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp3_in ⊢
          rcases hp3_in with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        exact OMA.OddWeirdSixH2.solve_B_ge3_1 hn21 ha hdef hp3 hp4 hp5 hp6 h34 h45 h56
          he1_3 he3' he4 he5 he6 hp3_7 hn
    · have he1_2 : e1 = 2 := by omega
      subst he1_2
      have hp3_le31 : p3 ≤ 31 := by
        by_contra! hgt31
        have h37 : 37 ≤ p3 := OMA.OddWeirdSixH2.next_prime_ge 32 37 hp3 (by omega) (by decide)
        have h39 : 39 ≤ p4 := by have := OMA.OddWeirdSixH2.odd_prime_step hp3 hp4 (by omega) h34; omega
        have h41 : 41 ≤ p5 := by have := OMA.OddWeirdSixH2.odd_prime_step hp4 hp5 (by omega) h45; omega
        have h43 : 43 ≤ p6 := by have := OMA.OddWeirdSixH2.odd_prime_step hp5 hp6 (by omega) h56; omega
        have hgt := Nat.abundant_iff_sum_divisors.mp ha
        rw [OMA.OddWeirdSixH2.sigma_eq_prod_six (by decide) (by decide) hp3 hp4 hp5 hp6
          (by decide) h53 h34 h45 h56 hn, show OMA.OddWeirdSixH2.powerSum 3 2 = 13 by decide] at hgt
        have hc2 := OMA.OddWeirdSixH2.powerSum_step_le_ceil (p := 5) (b := 5) (e := e2) (by decide) le_rfl
        have hc3 := OMA.OddWeirdSixH2.powerSum_step_le_ceil (p := p3) (b := 37) (e := e3) (by decide) h37
        have hc4 := OMA.OddWeirdSixH2.powerSum_step_le_ceil (p := p4) (b := 39) (e := e4) (by decide) h39
        have hc5 := OMA.OddWeirdSixH2.powerSum_step_le_ceil (p := p5) (b := 41) (e := e5) (by decide) h41
        have hc6 := OMA.OddWeirdSixH2.powerSum_step_le_ceil (p := p6) (b := 43) (e := e6) (by decide) h43
        have hprod := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hc2 hc3) hc4) hc5) hc6
        have hm := Nat.mul_lt_mul_of_pos_right hgt (by norm_num : 0 < 4 * 36 * 38 * 40 * 42)
        have hL : 2 * n * (4 * 36 * 38 * 40 * 42) =
            (2 * 9 * 4 * 36 * 38 * 40 * 42) * (5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) := by
          rw [hn]; ring
        have hR : 13 * OMA.OddWeirdSixH2.powerSum 5 e2 * OMA.OddWeirdSixH2.powerSum p3 e3 *
            OMA.OddWeirdSixH2.powerSum p4 e4 * OMA.OddWeirdSixH2.powerSum p5 e5 *
            OMA.OddWeirdSixH2.powerSum p6 e6 * (4 * 36 * 38 * 40 * 42) ≤
            (13 * 5 * 37 * 39 * 41 * 43) * (5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) := by
          calc _ = 13 * (((((OMA.OddWeirdSixH2.powerSum 5 e2 * 4) * (OMA.OddWeirdSixH2.powerSum p3 e3 * 36)) *
                  (OMA.OddWeirdSixH2.powerSum p4 e4 * 38)) * (OMA.OddWeirdSixH2.powerSum p5 e5 * 40)) *
                  (OMA.OddWeirdSixH2.powerSum p6 e6 * 42)) := by ring
            _ ≤ 13 * (((((5 * 5 ^ e2) * (37 * p3 ^ e3)) * (39 * p4 ^ e4)) * (41 * p5 ^ e5)) * (43 * p6 ^ e6)) :=
                Nat.mul_le_mul_left 13 hprod
            _ = _ := by ring
        have hm' : (2 * 9 * 4 * 36 * 38 * 40 * 42) * (5 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) <
            13 * OMA.OddWeirdSixH2.powerSum 5 e2 * OMA.OddWeirdSixH2.powerSum p3 e3 *
            OMA.OddWeirdSixH2.powerSum p4 e4 * OMA.OddWeirdSixH2.powerSum p5 e5 *
            OMA.OddWeirdSixH2.powerSum p6 e6 * (4 * 36 * 38 * 40 * 42) := by
          rw [← hL]; exact hm
        have hlt := lt_of_lt_of_le hm' hR
        have := Nat.lt_of_mul_lt_mul_right hlt
        omega
      have hp3_7 : p3 ∈ [11, 13, 17, 19, 23, 29, 31] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp3_in ⊢
        rcases hp3_in with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      by_cases he2_2 : 2 ≤ e2
      · exact OMA.OddWeirdSixH2.solve_B_2_ge2 hn21 ha hdef hp3 hp4 hp5 hp6 h34 h45 h56
          he2_2 he3' he4 he5 he6 hp3_7 hn hd3_m hdeltaM35
      · have he2_1 : e2 = 1 := by omega
        subst he2_1
        have hp3_le19 : p3 ≤ 19 := by
          by_contra! hgt19
          have h23 : 23 ≤ p3 := OMA.OddWeirdSixH2.next_prime_ge 20 23 hp3 (by omega) (by decide)
          have h29 : 29 ≤ p4 := OMA.OddWeirdSixH2.next_prime_ge 24 29 hp4 (by omega) (by decide)
          have h31 : 31 ≤ p5 := OMA.OddWeirdSixH2.next_prime_ge 30 31 hp5 (by omega) (by decide)
          have h37 : 37 ≤ p6 := OMA.OddWeirdSixH2.next_prime_ge 32 37 hp6 (by omega) (by decide)
          have hgt := Nat.abundant_iff_sum_divisors.mp ha
          rw [OMA.OddWeirdSixH2.sigma_eq_prod_six (by decide) (by decide) hp3 hp4 hp5 hp6
            (by decide) h53 h34 h45 h56 hn, show OMA.OddWeirdSixH2.powerSum 3 2 = 13 by decide,
            show OMA.OddWeirdSixH2.powerSum 5 1 = 6 by decide] at hgt
          have hc3 := OMA.OddWeirdSixH2.powerSum_step_le_ceil (p := p3) (b := 23) (e := e3) (by decide) h23
          have hc4 := OMA.OddWeirdSixH2.powerSum_step_le_ceil (p := p4) (b := 29) (e := e4) (by decide) h29
          have hc5 := OMA.OddWeirdSixH2.powerSum_step_le_ceil (p := p5) (b := 31) (e := e5) (by decide) h31
          have hc6 := OMA.OddWeirdSixH2.powerSum_step_le_ceil (p := p6) (b := 37) (e := e6) (by decide) h37
          have hprod := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hc3 hc4) hc5) hc6
          have hm := Nat.mul_lt_mul_of_pos_right hgt (by norm_num : 0 < 22 * 28 * 30 * 36)
          have hL : 2 * n * (22 * 28 * 30 * 36) =
              (2 * 45 * 22 * 28 * 30 * 36) * (p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) := by
            rw [hn]; ring
          have hR : 13 * 6 * OMA.OddWeirdSixH2.powerSum p3 e3 * OMA.OddWeirdSixH2.powerSum p4 e4 *
              OMA.OddWeirdSixH2.powerSum p5 e5 * OMA.OddWeirdSixH2.powerSum p6 e6 * (22 * 28 * 30 * 36) ≤
              (78 * 23 * 29 * 31 * 37) * (p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) := by
            calc _ = 78 * ((((OMA.OddWeirdSixH2.powerSum p3 e3 * 22) * (OMA.OddWeirdSixH2.powerSum p4 e4 * 28)) *
                    (OMA.OddWeirdSixH2.powerSum p5 e5 * 30)) * (OMA.OddWeirdSixH2.powerSum p6 e6 * 36)) := by ring
              _ ≤ 78 * ((((23 * p3 ^ e3) * (29 * p4 ^ e4)) * (31 * p5 ^ e5)) * (37 * p6 ^ e6)) :=
                  Nat.mul_le_mul_left 78 hprod
              _ = _ := by ring
          have hm' : (2 * 45 * 22 * 28 * 30 * 36) * (p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) <
              13 * 6 * OMA.OddWeirdSixH2.powerSum p3 e3 * OMA.OddWeirdSixH2.powerSum p4 e4 *
              OMA.OddWeirdSixH2.powerSum p5 e5 * OMA.OddWeirdSixH2.powerSum p6 e6 * (22 * 28 * 30 * 36) := by
            rw [← hL]; exact hm
          have hlt := lt_of_lt_of_le hm' hR
          have := Nat.lt_of_mul_lt_mul_right hlt
          omega
        have hp3_4 : p3 ∈ [11, 13, 17, 19] := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp3_7 ⊢
          rcases hp3_7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        exact OMA.OddWeirdSixH2.solve_B_2_1 hn21 ha hdef hp3 hp4 hp5 hp6 h34 h45 h56
          he3' he4 he5 he6 hp3_4 hn
