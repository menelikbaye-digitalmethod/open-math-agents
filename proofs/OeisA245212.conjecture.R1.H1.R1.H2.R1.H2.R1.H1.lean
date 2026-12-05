import OMAReductions.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Bounds on the prime support from the two normalized divisor sums. -/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace A245212Support

private def geom (p e : ℕ) : ℕ := ∑ j ∈ range (e + 1), p ^ j
private def moment (p e : ℕ) : ℕ := ∑ j ∈ range (e + 1), p ^ j * (j + 1)
private def top (p e : ℕ) : ℕ := p ^ e * (e + 1)

-- The multiplicative divisor moment follows OeisA245212.conjecture.R1.H1.R1.H2.R1.H3.
private def divisorMoment : ArithmeticFunction ℕ :=
  (ArithmeticFunction.id.pmul (σ 0)) * ArithmeticFunction.zeta

private theorem divisorMoment_mult : divisorMoment.IsMultiplicative :=
  (isMultiplicative_id.pmul isMultiplicative_sigma).mul isMultiplicative_zeta

private theorem divisorMoment_apply (n : ℕ) :
    divisorMoment n = ∑ d ∈ n.divisors, d * #d.divisors := by
  rw [divisorMoment, mul_zeta_apply]
  simp only [pmul_apply, id_apply, sigma_zero_apply]

private theorem divisorMoment_power {p : ℕ} (e : ℕ) (hp : p.Prime) :
    divisorMoment (p ^ e) = moment p e := by
  rw [divisorMoment_apply, Nat.sum_divisors_prime_pow hp, moment]
  refine sum_congr rfl fun j _ => ?_
  rw [Nat.divisors_prime_pow hp, card_map, card_range]

private theorem sigma_power {p : ℕ} (e : ℕ) (hp : p.Prime) :
    σ 1 (p ^ e) = geom p e := by
  rw [sigma_apply_prime_pow hp, geom]
  simp only [mul_one]

private theorem tau_power {p : ℕ} (e : ℕ) (hp : p.Prime) :
    #(p ^ e).divisors = e + 1 := by
  rw [Nat.divisors_prime_pow hp, card_map, card_range]

private theorem balance {p q r k e f g : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp5 : 5 ≤ p) (hpq : p < q) (hqr : q < r)
    (h : let n := 3 ^ k * p ^ e * q ^ f * r ^ g; OeisA245212.a n = (σ 1 n : ℤ)) :
    moment 3 k * moment p e * moment q f * moment r g +
      geom 3 k * geom p e * geom q f * geom r g =
        2 * (top 3 k * top p e * top q f * top r g) := by
  let n := 3 ^ k * p ^ e * q ^ f * r ^ g
  change OeisA245212.a n = (σ 1 n : ℤ) at h
  have hn : n ≠ 0 := by
    dsimp [n]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by positivity)
      (pow_ne_zero _ hp.ne_zero)) (pow_ne_zero _ hq.ne_zero)) (pow_ne_zero _ hr.ne_zero)
  have split : (∑ d ∈ n.divisors, d * #d.divisors) =
      n * #n.divisors + ∑ d ∈ n.properDivisors, d * #d.divisors := by
    conv_lhs => rw [← Nat.insert_self_properDivisors hn]
    rw [sum_insert Nat.self_notMem_properDivisors]
  have hb : divisorMoment n + σ 1 n = 2 * (n * #n.divisors) := by
    rw [divisorMoment_apply]
    unfold OeisA245212.a at h
    zify
    have hs := congrArg (fun m : ℕ => (m : ℤ)) split
    push_cast at hs
    linarith only [h, hs]
  have primePowCoprime {u v i j : ℕ} (hu : u.Prime) (hv : v.Prime) (hne : u ≠ v) :
      (u ^ i).Coprime (v ^ j) := ((Nat.coprime_primes hu hv).2 hne).pow i j
  have c1 : (3 ^ k).Coprime (p ^ e) := primePowCoprime Nat.prime_three hp (by omega)
  have c2 : (3 ^ k * p ^ e).Coprime (q ^ f) := Nat.Coprime.mul_left
    (primePowCoprime Nat.prime_three hq (by omega)) (primePowCoprime hp hq (by omega))
  have c3 : (3 ^ k * p ^ e * q ^ f).Coprime (r ^ g) := Nat.Coprime.mul_left
    (Nat.Coprime.mul_left (primePowCoprime Nat.prime_three hr (by omega))
      (primePowCoprime hp hr (by omega))) (primePowCoprime hq hr (by omega))
  dsimp only [n] at hb
  rw [divisorMoment_mult.map_mul_of_coprime c3, divisorMoment_mult.map_mul_of_coprime c2,
    divisorMoment_mult.map_mul_of_coprime c1, divisorMoment_power _ Nat.prime_three,
    divisorMoment_power _ hp, divisorMoment_power _ hq, divisorMoment_power _ hr,
    isMultiplicative_sigma.map_mul_of_coprime c3, isMultiplicative_sigma.map_mul_of_coprime c2,
    isMultiplicative_sigma.map_mul_of_coprime c1, sigma_power _ Nat.prime_three,
    sigma_power _ hp, sigma_power _ hq, sigma_power _ hr,
    c3.card_divisors_mul, c2.card_divisors_mul, c1.card_divisors_mul,
    tau_power _ Nat.prime_three, tau_power _ hp, tau_power _ hq, tau_power _ hr] at hb
  rw [hb]
  simp only [top]
  ring

private theorem geom_succ (p e : ℕ) : geom p (e + 1) = geom p e + p ^ (e + 1) :=
  sum_range_succ _ _

private theorem moment_succ (p e : ℕ) :
    moment p (e + 1) = moment p e + p ^ (e + 1) * (e + 1 + 1) :=
  sum_range_succ _ _

private theorem power_sums (p e : ℕ) :
    ((p : ℚ) - 1) * (geom p e : ℚ) + 1 = (p : ℚ) ^ (e + 1) ∧
      ((p : ℚ) - 1) * (moment p e : ℚ) + (geom p e : ℚ) = (p : ℚ) * (top p e : ℚ) := by
  induction e with
  | zero => simp [geom, moment, top]
  | succ e ih =>
    obtain ⟨hg, hm⟩ := ih
    rw [geom_succ, moment_succ]
    simp only [top, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_pow, pow_succ] at hg hm ⊢
    exact ⟨by linear_combination hg, by linear_combination hm⟩

private def ratio (p e : ℕ) : ℚ := (geom p e : ℚ) / (top p e : ℚ)
private def weight (p : ℕ) (b : ℚ) : ℚ := ((p : ℚ) - b) / ((p : ℚ) - 1)
private def euler (p : ℕ) : ℚ := weight p 0

private theorem codiv_pos {p : ℕ} (hp : 2 ≤ p) : (0 : ℚ) < p - 1 := by
  have h : (2 : ℚ) ≤ p := by exact_mod_cast hp
  linarith

private theorem top_pos {p : ℕ} (e : ℕ) (hp : 2 ≤ p) : (0 : ℚ) < top p e := by
  have h : 0 < p := by omega
  unfold top
  positivity

private theorem weight_ratio {p : ℕ} (e : ℕ) (hp : 2 ≤ p) :
    weight p (ratio p e) = (moment p e : ℚ) / (top p e : ℚ) := by
  have ht := (top_pos e hp).ne'
  have hd := (codiv_pos hp).ne'
  unfold weight ratio
  field_simp [ht, hd]
  linear_combination -(power_sums p e).2

private theorem ratio_formula {p : ℕ} (e : ℕ) (hp : 2 ≤ p) :
    ratio p e = ((p : ℚ) - ((p : ℚ)⁻¹) ^ e) / (((p : ℚ) - 1) * ((e : ℚ) + 1)) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have hd := (codiv_pos hp).ne'
  have h := (power_sums p e).1
  rw [pow_succ] at h
  simp only [ratio, top, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, inv_pow]
  field_simp [pow_ne_zero _ hp0, hd]
  linear_combination h

private theorem normalized {p q r k e f g : ℕ} (hp : 5 ≤ p) (hq : p < q) (hr : q < r)
    (h : moment 3 k * moment p e * moment q f * moment r g +
      geom 3 k * geom p e * geom q f * geom r g =
        2 * (top 3 k * top p e * top q f * top r g)) :
    weight 3 (ratio 3 k) * weight p (ratio p e) * weight q (ratio q f) * weight r (ratio r g) +
      ratio 3 k * ratio p e * ratio q f * ratio r g = 2 := by
  have h3 : 2 ≤ (3 : ℕ) := by decide
  have hp' : 2 ≤ p := by omega
  have hq' : 2 ≤ q := by omega
  have hr' : 2 ≤ r := by omega
  rw [weight_ratio k h3, weight_ratio e hp', weight_ratio f hq', weight_ratio g hr']
  simp only [ratio]
  have H := congrArg (fun m : ℕ => (m : ℚ)) h
  push_cast at H
  field_simp [(top_pos k h3).ne', (top_pos e hp').ne', (top_pos f hq').ne', (top_pos g hr').ne']
  linear_combination H

private theorem inv_bounds {p : ℕ} (hp : 2 ≤ p) :
    0 ≤ (p : ℚ)⁻¹ ∧ (p : ℚ)⁻¹ ≤ 1 := by
  have h : (1 : ℚ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  exact ⟨by positivity, inv_le_one_of_one_le₀ h⟩

-- The exponent monotonicity follows OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H1.
private theorem ratio_avg {p : ℕ} (e : ℕ) (hp : 2 ≤ p) :
    ratio p e = (∑ j ∈ range (e + 1), ((p : ℚ)⁻¹) ^ j) / ((e : ℚ) + 1) := by
  have h : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  rw [ratio, top, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, div_mul_eq_div_div]
  congr 1
  rw [geom, Nat.cast_sum, Finset.sum_div]
  rw [← Finset.sum_range_reflect (fun j => ((p : ℚ)⁻¹) ^ j) (e + 1)]
  apply sum_congr rfl
  intro j hj
  have hje : j ≤ e := Nat.lt_succ_iff.mp (mem_range.mp hj)
  push_cast
  rw [inv_pow, div_eq_iff (pow_ne_zero e h)]
  rw [inv_mul_eq_div, eq_div_iff (pow_ne_zero _ h), ← pow_add, Nat.add_sub_of_le hje]

private theorem ratio_anti {p : ℕ} (hp : 2 ≤ p) : Antitone (ratio p) := by
  apply antitone_nat_of_succ_le
  intro e
  rw [ratio_avg (e + 1) hp, ratio_avg e hp, sum_range_succ]
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  obtain ⟨h0, h1⟩ := inv_bounds hp
  have H : ∑ _j ∈ range (e + 1), ((p : ℚ)⁻¹) ^ (e + 1) ≤
      ∑ j ∈ range (e + 1), ((p : ℚ)⁻¹) ^ j :=
    sum_le_sum (fun j hj => pow_le_pow_of_le_one h0 h1 (mem_range.mp hj).le)
  simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at H
  linarith only [H]

private theorem euler_anti {p m : ℕ} (hm : 2 ≤ m) (hmp : m ≤ p) : euler p ≤ euler m := by
  have hp : 2 ≤ p := hm.trans hmp
  have h : (m : ℚ) ≤ p := by exact_mod_cast hmp
  simp only [euler, weight, sub_zero]
  rw [div_le_div_iff₀ (codiv_pos hp) (codiv_pos hm)]
  nlinarith only [h]

private theorem euler_pos {p : ℕ} (hp : 2 ≤ p) : 0 < euler p := by
  have h : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
  simpa only [euler, weight, sub_zero] using div_pos h (codiv_pos hp)

private def exponentRecip (e : ℕ) : ℚ := 1 / ((e : ℚ) + 1)

private theorem ratio_bounds {p : ℕ} (e : ℕ) (hp : 2 ≤ p) :
    exponentRecip e ≤ ratio p e ∧ ratio p e ≤ euler p * exponentRecip e := by
  have hden : 0 < ((p : ℚ) - 1) * ((e : ℚ) + 1) := mul_pos (codiv_pos hp) (by positivity)
  obtain ⟨h0, h1⟩ := inv_bounds hp
  rw [ratio_formula e hp]
  constructor
  · have hh : exponentRecip e = ((p : ℚ) - 1) / (((p : ℚ) - 1) * ((e : ℚ) + 1)) := by
      unfold exponentRecip
      field_simp [(codiv_pos hp).ne']
    rw [hh]
    exact div_le_div_of_nonneg_right (by linarith [pow_le_one₀ (n := e) h0 h1]) hden.le
  · simp only [euler, weight, sub_zero, exponentRecip, div_mul_div_comm, mul_one]
    exact div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg h0 _)) hden.le

private theorem ratio_pos {p : ℕ} (e : ℕ) (hp : 2 ≤ p) : 0 < ratio p e :=
  (show 0 < exponentRecip e by unfold exponentRecip; positivity).trans_le (ratio_bounds e hp).1

private theorem exponentRecip_anti : Antitone exponentRecip := by
  intro a b hab
  have h : (a : ℚ) ≤ b := by exact_mod_cast hab
  unfold exponentRecip
  exact one_div_le_one_div_of_le (by positivity) (by linarith only [h])

private theorem ratio_le_of_ge {p e m j : ℕ} (hm : 2 ≤ m) (hp : m ≤ p) (he : j ≤ e) :
    ratio p e ≤ euler m * exponentRecip j := by
  refine (ratio_bounds e (hm.trans hp)).2.trans ?_
  exact mul_le_mul (euler_anti hm hp) (exponentRecip_anti he)
    (by unfold exponentRecip; positivity) (euler_pos hm).le

private theorem weight_anti {p : ℕ} (hp : 2 ≤ p) : Antitone (weight p) := by
  intro a b h
  unfold weight
  exact div_le_div_of_nonneg_right (sub_le_sub_left h _) (codiv_pos hp).le

private theorem weight_one {p : ℕ} (hp : 2 ≤ p) : weight p 1 = 1 := by
  simp [weight, (codiv_pos hp).ne']

private theorem weight_gt_one {p e : ℕ} (hp : 3 ≤ p) (he : 1 ≤ e) :
    1 < weight p (ratio p e) := by
  have hp' : 2 ≤ p := by omega
  have h := ratio_le_of_ge (m := 3) (j := 1) (by decide) hp he
  norm_num [euler, weight, exponentRecip] at h
  unfold weight
  rw [lt_div_iff₀ (codiv_pos hp')]
  linarith only [h]

private theorem mul3_le {a b c A B C : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hA : a ≤ A) (hB : b ≤ B) (hC : c ≤ C) : a * b * c ≤ A * B * C :=
  mul_le_mul (mul_le_mul hA hB hb (ha.trans hA)) hC hc
    (mul_nonneg (ha.trans hA) (hb.trans hB))

private theorem euler_product {p q r k e f g : ℕ} (hp : 5 ≤ p) (hq : p < q) (hr : q < r)
    (he : 1 ≤ e) (hf : 1 ≤ f) (hg : 1 ≤ g)
    (h : weight 3 (ratio 3 k) * weight p (ratio p e) * weight q (ratio q f) * weight r (ratio r g) +
      ratio 3 k * ratio p e * ratio q f * ratio r g = 2) :
    2 < 3 / 2 * (euler p * euler q * euler r) := by
  have hp' : 2 ≤ p := by omega
  have hq' : 2 ≤ q := by omega
  have hr' : 2 ≤ r := by omega
  have yp := ratio_pos e hp'
  have yq := ratio_pos f hq'
  have yr := ratio_pos g hr'
  have xp := weight_gt_one (by omega : 3 ≤ p) he
  have xq := weight_gt_one (by omega : 3 ≤ q) hf
  have xr := weight_gt_one (by omega : 3 ≤ r) hg
  let X := weight p (ratio p e) * weight q (ratio q f) * weight r (ratio r g)
  let Y := ratio p e * ratio q f * ratio r g
  have hy : Y ≤ (5 / 8) * (5 / 8) * (5 / 8) := by
    have B {s i : ℕ} (hs : 5 ≤ s) (hi : 1 ≤ i) : ratio s i ≤ 5 / 8 := by
      have H := ratio_le_of_ge (by decide : 2 ≤ 5) hs hi
      norm_num [euler, weight, exponentRecip] at H
      exact H
    exact mul3_le yp.le yq.le yr.le (B hp he) (B (by omega) hf) (B (by omega) hg)
  have hx : 1 * 1 * 1 ≤ X := mul3_le (by norm_num) (by norm_num) (by norm_num) xp.le xq.le xr.le
  have hsep : Y < X / 2 := by linarith only [hy, hx]
  have hz : (3 - ratio 3 k) / 2 * X + ratio 3 k * Y = 2 := by
    simp only [weight, Nat.cast_ofNat] at h ⊢
    convert h using 1
    dsimp [X, Y, weight]
    ring
  have H := mul_lt_mul_of_pos_left hsep (ratio_pos k (by decide : 2 ≤ 3))
  have hX : X ≤ euler p * euler q * euler r := by
    exact mul3_le (by linarith only [xp]) (by linarith only [xq]) (by linarith only [xr])
      (weight_anti hp' yp.le) (weight_anti hq' yq.le) (weight_anti hr' yr.le)
  have hpX : 2 < 3 / 2 * X := by nlinarith only [hz, H]
  linarith only [hpX, hX]

private theorem euler_compare {a b c p q r : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hp : a ≤ p) (hq : b ≤ q) (hr : c ≤ r) :
    3 / 2 * (euler p * euler q * euler r) ≤ 3 / 2 * (euler a * euler b * euler c) := by
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact mul3_le (euler_pos (ha.trans hp)).le (euler_pos (hb.trans hq)).le (euler_pos (hc.trans hr)).le
    (euler_anti ha hp) (euler_anti hb hq) (euler_anti hc hr)

private def cutoff : ℕ := 1000000000000000000

private theorem first_two {p q r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hpq : p < q) (hqr : q < r)
    (h : 2 < 3 / 2 * (euler p * euler q * euler r)) :
    (p = 5 ∨ p = 7) ∧ q ≤ 31 := by
  have hp11 : p < 11 := by
    by_contra! h11
    have H := euler_compare (a := 11) (b := 12) (c := 13)
      (by decide) (by decide) (by decide) h11 (show 12 ≤ q by omega) (show 13 ≤ r by omega)
    norm_num [euler, weight] at h H
    linarith only [h, H]
  have hq31 : q ≤ 31 := by
    by_contra! h32
    have H := euler_compare (a := 5) (b := 32) (c := 33)
      (by decide) (by decide) (by decide) hp5 (show 32 ≤ q by omega) (show 33 ≤ r by omega)
    norm_num [euler, weight] at h H
    linarith only [h, H]
  refine ⟨?_, hq31⟩
  interval_cases p <;> first | exact Or.inl rfl | exact Or.inr rfl | norm_num at hp

private theorem large_prefix {p q r : ℕ} (hq : q.Prime) (hpq : p < q) (hr : cutoff ≤ r)
    (hp : p = 5 ∨ p = 7) (h : 2 < 3 / 2 * (euler p * euler q * euler r)) :
    p = 5 ∧ (q = 7 ∨ q = 11 ∨ q = 13) := by
  have hr' : 1000 ≤ r := (by decide : 1000 ≤ cutoff).trans hr
  rcases hp with rfl | rfl
  · have h17 : q < 17 := by
      by_contra! hn
      have H := euler_compare (a := 5) (b := 17) (c := 1000)
        (by decide) (by decide) (by decide) le_rfl hn hr'
      norm_num [euler, weight] at h H
      linarith only [h, H]
    refine ⟨rfl, ?_⟩
    interval_cases q <;> first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr rfl)
    | norm_num at hq
  · have hq11 : 11 ≤ q := by
      by_contra! hs
      interval_cases q <;> norm_num at hq
    have H := euler_compare (a := 7) (b := 11) (c := 1000)
      (by decide) (by decide) (by decide) le_rfl hq11 hr'
    norm_num [euler, weight] at h H
    linarith only [h, H]

private def limitValue (q : ℕ) (a b c t : ℚ) : ℚ :=
  weight 3 a * weight 5 b * weight q c + a * b * c * t

private def threshold : ℚ := 2 - 2 / (cutoff : ℚ)

private theorem large_bounds {q r k e f g : ℕ} (hq : 3 ≤ q) (hr : cutoff ≤ r) (hg : 1 ≤ g)
    (hk : 1 ≤ k) (he : 1 ≤ e) (hf : 1 ≤ f)
    (h : weight 3 (ratio 3 k) * weight 5 (ratio 5 e) * weight q (ratio q f) * weight r (ratio r g) +
      ratio 3 k * ratio 5 e * ratio q f * ratio r g = 2) :
    threshold ≤ limitValue q (ratio 3 k) (ratio 5 e) (ratio q f) (exponentRecip g) ∧
      limitValue q (ratio 3 k) (ratio 5 e) (ratio q f) (exponentRecip g) < 2 := by
  have hr3 : 3 ≤ r := (by decide : 3 ≤ cutoff).trans hr
  have hr2 : 2 ≤ r := by omega
  have hq2 : 2 ≤ q := by omega
  let A := weight 3 (ratio 3 k) * weight 5 (ratio 5 e) * weight q (ratio q f)
  let B := ratio 3 k * ratio 5 e * ratio q f
  have hA : 0 < A := by
    have h3 := weight_gt_one (by decide : 3 ≤ 3) hk
    have h5 := weight_gt_one (by decide : 3 ≤ 5) he
    have hq' := weight_gt_one hq hf
    exact mul_pos (mul_pos (by linarith only [h3]) (by linarith only [h5])) (by linarith only [hq'])
  have hB : 0 ≤ B :=
    mul_nonneg (mul_nonneg (ratio_pos k (by decide : 2 ≤ 3)).le
      (ratio_pos e (by decide : 2 ≤ 5)).le) (ratio_pos f hq2).le
  change A * weight r (ratio r g) + B * ratio r g = 2 at h
  change threshold ≤ A + B * exponentRecip g ∧ A + B * exponentRecip g < 2
  obtain ⟨hl, hu⟩ := ratio_bounds g hr2
  have hw := weight_anti hr2 (ratio_pos g hr2).le
  have hupper : 2 ≤ euler r * (A + B * exponentRecip g) := by
    have H1 := mul_le_mul_of_nonneg_left hw hA.le
    change A * weight r (ratio r g) ≤ A * euler r at H1
    have H2 := mul_le_mul_of_nonneg_left hu hB
    nlinarith only [h, H1, H2]
  constructor
  · have hE := euler_anti (by decide : 2 ≤ cutoff) hr
    have hF : 0 ≤ A + B * exponentRecip g :=
      add_nonneg hA.le (mul_nonneg hB (by unfold exponentRecip; positivity))
    have ht := hupper.trans (mul_le_mul_of_nonneg_right hE hF)
    norm_num [euler, weight, cutoff, threshold] at ht ⊢
    linarith only [ht]
  · have Ha := mul_lt_mul_of_pos_left (weight_gt_one hr3 hg) hA
    have Hb := mul_le_mul_of_nonneg_left hl hB
    linarith only [h, Ha, Hb]

-- Concatenation of geometric sums and their first moments, evaluated in ZMod below.
private def seriesData {R : Type*} [CommSemiring R] (x : R) (n : ℕ) : R × R × R :=
  (x ^ n, ∑ j ∈ range n, x ^ j, ∑ j ∈ range n, x ^ j * ((j : R) + 1))

private def joinSeries {R : Type*} [CommSemiring R] (n : ℕ) (u v : R × R × R) : R × R × R :=
  (u.1 * v.1, u.2.1 + u.1 * v.2.1, u.2.2 + u.1 * (v.2.2 + (n : R) * v.2.1))

private theorem joinSeries_spec {R : Type*} [CommSemiring R] (x : R) (n m : ℕ) :
    joinSeries n (seriesData x n) (seriesData x m) = seriesData x (n + m) := by
  simp only [joinSeries, seriesData, Prod.mk.injEq, pow_add, true_and]
  constructor
  · rw [sum_range_add, mul_sum]
    simp [pow_add]
  · rw [sum_range_add, mul_sum, ← sum_add_distrib, mul_sum]
    congr 1
    apply sum_congr rfl
    intro j _
    push_cast
    rw [pow_add]
    ring

private def fastSeries {R : Type*} [CommSemiring R] (x : R) : ℕ → R × R × R :=
  Nat.binaryRec (1, 0, 0) fun b n data =>
    let doubled := joinSeries n data data
    if b then joinSeries (n + n) doubled (x, 1, 1) else doubled

private theorem fastSeries_spec {R : Type*} [CommSemiring R] (x : R) (n : ℕ) :
    fastSeries x n = seriesData x n := by
  induction n using Nat.binaryRec with
  | zero => simp [fastSeries, seriesData]
  | bit b n ih =>
    rw [fastSeries, Nat.binaryRec_eq b n (Or.inl (by simp [joinSeries]))]
    change (if b then joinSeries (n + n) (joinSeries n (fastSeries x n) (fastSeries x n)) (x, 1, 1)
      else joinSeries n (fastSeries x n) (fastSeries x n)) = seriesData x (Nat.bit b n)
    have h1 : (x, 1, 1) = seriesData x 1 := by simp [seriesData]
    rw [ih, joinSeries_spec, h1]
    cases b <;> simp [Nat.bit, two_mul, joinSeries_spec]

private def localResidue {m : ℕ} (x : ZMod m) (e : ℕ) : ZMod m × ZMod m × ZMod m :=
  let (power, sum, weighted) := fastSeries x e
  let last := power * ((e : ZMod m) + 1)
  (weighted + last, sum + power, last)

private theorem localResidue_spec (m p e : ℕ) :
    localResidue (p : ZMod m) e = ((moment p e : ZMod m), (geom p e : ZMod m), (top p e : ZMod m)) := by
  rw [localResidue, fastSeries_spec]
  simp [seriesData, moment, geom, top, sum_range_succ]

private def residueTest (m q k e f g : ℕ) : Bool :=
  let (w₃, s₃, t₃) := localResidue (3 : ZMod m) k
  let (w₅, s₅, t₅) := localResidue (5 : ZMod m) e
  let (w₁, s₁, t₁) := localResidue (q : ZMod m) f
  (List.range m).all fun a =>
    if a.Coprime m then
      let (w₂, s₂, t₂) := localResidue (a : ZMod m) g
      decide (w₃ * w₅ * w₁ * w₂ + s₃ * s₅ * s₁ * s₂ ≠ 2 * (t₃ * t₅ * t₁ * t₂))
    else true

private theorem residue_excludes {m q k e f g r : ℕ} (hm : 0 < m) (hmr : m < cutoff)
    (hr : r.Prime) (hrLarge : cutoff ≤ r) (ht : residueTest m q k e f g = true)
    (h : moment 3 k * moment 5 e * moment q f * moment r g +
      geom 3 k * geom 5 e * geom q f * geom r g =
        2 * (top 3 k * top 5 e * top q f * top r g)) : False := by
  have hcop : r.Coprime m := hr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hm (hmr.trans_le hrLarge))
  have hmod : (r % m).Coprime m := by
    rw [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hcop
  have H := congrArg (fun z : ℕ => (z : ZMod m)) h
  push_cast at H
  have test := ht
  unfold residueTest at test
  simp only [show (3 : ZMod m) = ((3 : ℕ) : ZMod m) by norm_num,
    show (5 : ZMod m) = ((5 : ℕ) : ZMod m) by norm_num,
    localResidue_spec m 3 k, localResidue_spec m 5 e, localResidue_spec m q f,
    List.all_eq_true, List.mem_range] at test
  have ha := test (r % m) (Nat.mod_lt r hm)
  change (if (r % m).Coprime m then _ else true) = true at ha
  rw [if_pos hmod, ZMod.natCast_mod, localResidue_spec] at ha
  simp only [decide_eq_true_eq] at ha
  exact ha H

private def exception (q k e f g : ℕ) : Bool :=
  (q == 13) && (e == 16) && ((k == 725 && f == 526591) || (k == 3159551 && f == 120)) &&
    decide (28515 ≤ g ∧ g ≤ 28519)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem exception_excludes {q k e f g r : ℕ} (hr : r.Prime) (hrLarge : cutoff ≤ r)
    (hx : exception q k e f g = true)
    (h : moment 3 k * moment 5 e * moment q f * moment r g +
      geom 3 k * geom 5 e * geom q f * geom r g =
        2 * (top 3 k * top 5 e * top q f * top r g)) : False := by
  simp [exception, and_assoc] at hx
  obtain ⟨rfl, rfl, hkf, hgl, hgu⟩ := hx
  rcases hkf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · interval_cases g
    · exact residue_excludes (m := 25) (by decide) (by decide) hr hrLarge (by decide +kernel) h
    · exact residue_excludes (m := 3) (by decide) (by decide) hr hrLarge (by decide +kernel) h
    · exact residue_excludes (m := 29) (by decide) (by decide) hr hrLarge (by decide +kernel) h
    · exact residue_excludes (m := 3) (by decide) (by decide) hr hrLarge (by decide +kernel) h
    · exact residue_excludes (m := 125) (by decide) (by decide) hr hrLarge (by decide +kernel) h
  · interval_cases g
    · exact residue_excludes (m := 5) (by decide) (by decide) hr hrLarge (by decide +kernel) h
    · exact residue_excludes (m := 3) (by decide) (by decide) hr hrLarge (by decide +kernel) h
    · exact residue_excludes (m := 5) (by decide) (by decide) hr hrLarge (by decide +kernel) h
    · exact residue_excludes (m := 3) (by decide) (by decide) hr hrLarge (by decide +kernel) h
    · exact residue_excludes (m := 25) (by decide) (by decide) hr hrLarge (by decide +kernel) h

-- A zero upper endpoint denotes an unbounded interval of exponents.
private structure Interval where
  lo : ℕ
  hi : ℕ

private def Interval.Fits (I : Interval) (e : ℕ) : Prop :=
  I.lo ≤ e ∧ (I.hi = 0 ∨ e ≤ I.hi)

-- Keeping a common denominator allows the endpoint tests to use integer arithmetic.
private structure Fraction where
  num : ℕ
  den : ℕ

private def Fraction.val (a : Fraction) : ℚ := (a.num : ℚ) / (a.den : ℚ)
private def Fraction.whole (n : ℕ) : Fraction := ⟨n, 1⟩
private def Fraction.sub (a b : Fraction) : Fraction :=
  ⟨a.num * b.den - b.num * a.den, a.den * b.den⟩
private def Fraction.mul (a b : Fraction) : Fraction := ⟨a.num * b.num, a.den * b.den⟩
private def Fraction.lt (a b : Fraction) : Bool := Nat.blt (a.num * b.den) (b.num * a.den)

private theorem Fraction.lt_correct {a b : Fraction} (ha : 0 < a.den) (hb : 0 < b.den) :
    a.lt b = true ↔ a.val < b.val := by
  simp only [Fraction.lt, Nat.blt_eq, Fraction.val]
  rw [div_lt_div_iff₀ (by exact_mod_cast ha) (by exact_mod_cast hb)]
  exact_mod_cast (Iff.rfl : a.num * b.den < b.num * a.den ↔ a.num * b.den < b.num * a.den)

private theorem Fraction.num_le_den {a : Fraction} (ha : 0 < a.den) (h : a.val ≤ 1) : a.num ≤ a.den := by
  have H : (a.num : ℚ) ≤ a.den := by
    simpa using (div_le_iff₀ (show (0 : ℚ) < a.den by exact_mod_cast ha)).mp h
  exact_mod_cast H

private def truncated (p e j : ℕ) : Fraction :=
  let power := p ^ j
  ⟨p * power - 1, (p - 1) * (e + 1) * power⟩

private def ideal (p e : ℕ) : Fraction := ⟨p, (p - 1) * (e + 1)⟩

private def seriesLow (p : ℕ) (I : Interval) : Fraction :=
  if I.hi == 0 then .whole 0 else truncated p I.hi (min I.hi 44)

private def seriesHigh (p : ℕ) (I : Interval) : Fraction :=
  if 44 < I.lo then ideal p I.lo else truncated p I.lo I.lo

private def avgLow (I : Interval) : Fraction := if I.hi == 0 then .whole 0 else ⟨1, I.hi + 1⟩
private def avgHigh (I : Interval) : Fraction := ⟨1, I.lo + 1⟩

private theorem truncated_den {p : ℕ} (e j : ℕ) (hp : 2 ≤ p) : 0 < (truncated p e j).den := by
  have h₁ : 0 < p - 1 := by omega
  have h₂ : 0 < p := by omega
  unfold truncated
  positivity

private theorem ideal_den {p : ℕ} (e : ℕ) (hp : 2 ≤ p) : 0 < (ideal p e).den := by
  have h : 0 < p - 1 := by omega
  unfold ideal
  positivity

private theorem seriesLow_den {p : ℕ} (I : Interval) (hp : 2 ≤ p) : 0 < (seriesLow p I).den := by
  unfold seriesLow
  split
  · decide
  · exact truncated_den _ _ hp

private theorem seriesHigh_den {p : ℕ} (I : Interval) (hp : 2 ≤ p) : 0 < (seriesHigh p I).den := by
  unfold seriesHigh
  split
  · exact ideal_den _ hp
  · exact truncated_den _ _ hp

private theorem avgLow_den (I : Interval) : 0 < (avgLow I).den := by
  unfold avgLow
  split
  · decide
  · simp
private theorem avgHigh_den (I : Interval) : 0 < (avgHigh I).den := by unfold avgHigh; positivity

private theorem truncated_val {p : ℕ} (e j : ℕ) (hp : 2 ≤ p) :
    (truncated p e j).val = ((p : ℚ) - ((p : ℚ)⁻¹) ^ j) / (((p : ℚ) - 1) * ((e : ℚ) + 1)) := by
  have hp0 : 0 < p := by omega
  have hpp : 1 ≤ p * p ^ j := Nat.succ_le_of_lt (by positivity)
  have h0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp0.ne'
  simp only [truncated, Fraction.val, Nat.cast_sub hpp, Nat.cast_sub (show 1 ≤ p by omega),
    Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, inv_pow]
  field_simp [pow_ne_zero _ h0, (codiv_pos hp).ne']

private theorem ideal_val {p : ℕ} (e : ℕ) (hp : 2 ≤ p) :
    (ideal p e).val = euler p * exponentRecip e := by
  simp [ideal, Fraction.val, euler, weight, exponentRecip, Nat.cast_sub (show 1 ≤ p by omega),
    div_eq_mul_inv, mul_comm, mul_left_comm]

private theorem seriesLow_correct {p e : ℕ} {I : Interval} (hp : 2 ≤ p) (h : I.Fits e) :
    (seriesLow p I).val ≤ ratio p e := by
  unfold seriesLow
  split
  · simpa [Fraction.val, Fraction.whole] using (ratio_pos e hp).le
  · rename_i hhi
    have H : e ≤ I.hi := h.2.resolve_left (by simpa using hhi)
    refine le_trans ?_ (ratio_anti hp H)
    rw [truncated_val _ _ hp, ratio_formula _ hp]
    obtain ⟨h0, h1⟩ := inv_bounds hp
    apply div_le_div_of_nonneg_right _ (mul_nonneg (codiv_pos hp).le (by positivity))
    exact sub_le_sub_left (pow_le_pow_of_le_one h0 h1 (min_le_left _ _)) _

private theorem seriesHigh_correct {p e : ℕ} {I : Interval} (hp : 2 ≤ p) (h : I.Fits e) :
    ratio p e ≤ (seriesHigh p I).val := by
  refine le_trans (ratio_anti hp h.1) ?_
  unfold seriesHigh
  split
  · rw [ideal_val _ hp]
    exact (ratio_bounds _ hp).2
  · rw [truncated_val _ _ hp, ratio_formula _ hp]

private theorem seriesHigh_ideal {p : ℕ} (I : Interval) (hp : 2 ≤ p) :
    (seriesHigh p I).val ≤ euler p * exponentRecip I.lo := by
  unfold seriesHigh
  split
  · rw [ideal_val _ hp]
  · rw [truncated_val _ _ hp, ← ratio_formula _ hp]
    exact (ratio_bounds _ hp).2

private theorem avgLow_correct {I : Interval} {e : ℕ} (h : I.Fits e) :
    (avgLow I).val ≤ exponentRecip e := by
  unfold avgLow
  split
  · have hh : 0 ≤ exponentRecip e := by unfold exponentRecip; positivity
    simpa [Fraction.val, Fraction.whole] using hh
  · rename_i hhi
    simpa [Fraction.val, exponentRecip] using exponentRecip_anti (h.2.resolve_left (by simpa using hhi))

private theorem avgHigh_correct {I : Interval} {e : ℕ} (h : I.Fits e) :
    exponentRecip e ≤ (avgHigh I).val := by
  simpa [avgHigh, Fraction.val, exponentRecip] using exponentRecip_anti h.1

private def endpointValue (q : ℕ) (a b c t : Fraction) : Fraction :=
  let d := 8 * (q - 1)
  ⟨(3 * a.den - a.num) * (5 * b.den - b.num) * (q * c.den - c.num) * t.den +
      d * a.num * b.num * c.num * t.num,
    d * a.den * b.den * c.den * t.den⟩

private theorem endpoint_den {q : ℕ} {a b c t : Fraction} (hq : 2 ≤ q)
    (ha : 0 < a.den) (hb : 0 < b.den) (hc : 0 < c.den) (ht : 0 < t.den) :
    0 < (endpointValue q a b c t).den := by
  have h : 0 < q - 1 := by omega
  unfold endpointValue
  positivity

private theorem endpoint_val {q : ℕ} {a b c t : Fraction} (hq : 2 ≤ q)
    (ha : 0 < a.den) (hb : 0 < b.den) (hc : 0 < c.den) (ht : 0 < t.den)
    (ha' : a.val ≤ 1) (hb' : b.val ≤ 1) (hc' : c.val ≤ 1) :
    (endpointValue q a b c t).val = limitValue q a.val b.val c.val t.val := by
  have ha'' : a.num ≤ 3 * a.den := (Fraction.num_le_den ha ha').trans (by omega)
  have hb'' : b.num ≤ 5 * b.den := (Fraction.num_le_den hb hb').trans (by omega)
  have hc'' : c.num ≤ q * c.den := (Fraction.num_le_den hc hc').trans
    (Nat.le_mul_of_pos_left _ (by omega))
  have hqa : 1 ≤ q := by omega
  have haQ : (a.den : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  have hbQ : (b.den : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have hcQ : (c.den : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
  have htQ : (t.den : ℚ) ≠ 0 := by exact_mod_cast ht.ne'
  unfold endpointValue limitValue weight Fraction.val
  push_cast [Nat.cast_sub ha'', Nat.cast_sub hb'', Nat.cast_sub hc'', Nat.cast_sub hqa]
  field_simp [haQ, hbQ, hcQ, htQ, (codiv_pos hq).ne']
  ring

private theorem weight_ge_one {p : ℕ} (hp : 2 ≤ p) {b : ℚ} (hb : b ≤ 1) : 1 ≤ weight p b := by
  rw [← weight_one hp]
  exact weight_anti hp hb

private theorem limit_anti_left {q : ℕ} (hq : 2 ≤ q) {a a' b c t : ℚ} (ha : a ≤ a')
    (hb : 0 ≤ b ∧ b ≤ 1) (hc : 0 ≤ c ∧ c ≤ 1) (ht : t ≤ 1 / 2) :
    limitValue q a' b c t ≤ limitValue q a b c t := by
  have hw : 1 * 1 ≤ weight 5 b * weight q c :=
    mul_le_mul (weight_ge_one (by decide : 2 ≤ 5) hb.2) (weight_ge_one hq hc.2)
      (by norm_num) (by linarith [weight_ge_one (by decide : 2 ≤ 5) hb.2])
  have hp : b * c * t ≤ 1 * 1 * (1 / 2) :=
    mul_le_mul_of_nonneg_left ht (mul_nonneg hb.1 hc.1) |>.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul hb.2 hc.2 hc.1 (by norm_num)) (by norm_num))
  have hD : limitValue q a b c t - limitValue q a' b c t =
      (a' - a) * (weight 5 b * weight q c / 2 - b * c * t) := by
    norm_num [limitValue, weight]
    ring
  apply sub_nonneg.mp
  rw [hD]
  exact mul_nonneg (sub_nonneg.mpr ha) (by linarith only [hw, hp])

private theorem limit_anti_middle {q : ℕ} (hq : 2 ≤ q) {a b b' c t : ℚ} (hb : b ≤ b')
    (ha : 0 ≤ a ∧ a ≤ 1 / 2) (hc : 0 ≤ c ∧ c ≤ 1) (ht : t ≤ 1 / 2) :
    limitValue q a b' c t ≤ limitValue q a b c t := by
  have hw : 1 * 1 ≤ weight 3 a * weight q c :=
    mul_le_mul (weight_ge_one (by decide : 2 ≤ 3) (by linarith only [ha.2])) (weight_ge_one hq hc.2)
      (by norm_num) (by linarith [weight_ge_one (by decide : 2 ≤ 3) (by linarith only [ha.2])])
  have hp : a * c * t ≤ (1 / 2) * 1 * (1 / 2) :=
    mul_le_mul_of_nonneg_left ht (mul_nonneg ha.1 hc.1) |>.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul ha.2 hc.2 hc.1 (by norm_num)) (by norm_num))
  have hD : limitValue q a b c t - limitValue q a b' c t =
      (b' - b) * (weight 3 a * weight q c / 4 - a * c * t) := by
    norm_num [limitValue, weight]
    ring
  apply sub_nonneg.mp
  rw [hD]
  exact mul_nonneg (sub_nonneg.mpr hb) (by linarith only [hw, hp])

private theorem limit_mono_last {q : ℕ} {a b c t t' : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht : t ≤ t') : limitValue q a b c t ≤ limitValue q a b c t' :=
  add_le_add_right (mul_le_mul_of_nonneg_left ht (mul_nonneg (mul_nonneg ha hb) hc)) _

private theorem limit_middle_endpoints {q : ℕ} {a b c t cl cu : ℚ} (hl : cl ≤ c) (hu : c ≤ cu) :
    min (limitValue q a b cl t) (limitValue q a b cu t) ≤ limitValue q a b c t ∧
      limitValue q a b c t ≤ max (limitValue q a b cl t) (limitValue q a b cu t) := by
  let slope := a * b * t - weight 3 a * weight 5 b / ((q : ℚ) - 1)
  have h (x : ℚ) : limitValue q a b x t = weight 3 a * weight 5 b * euler q + x * slope := by
    simp only [limitValue, weight, euler, slope, sub_zero, div_eq_mul_inv]
    ring
  simp only [h]
  by_cases hs : 0 ≤ slope
  · exact ⟨(min_le_left _ _).trans (add_le_add_right (mul_le_mul_of_nonneg_right hl hs) _),
      (add_le_add_right (mul_le_mul_of_nonneg_right hu hs) _).trans (le_max_right _ _)⟩
  · have hs' : slope ≤ 0 := (lt_of_not_ge hs).le
    exact ⟨(min_le_right _ _).trans (add_le_add_right (mul_le_mul_of_nonpos_right hu hs') _),
      (add_le_add_right (mul_le_mul_of_nonpos_right hl hs') _).trans (le_max_left _ _)⟩

private theorem limit_enclosure {q : ℕ} (hq : 2 ≤ q)
    {a b c t al au bl bu cl cu tl tu : ℚ}
    (ha : al ≤ a ∧ a ≤ au) (hb : bl ≤ b ∧ b ≤ bu)
    (hc : cl ≤ c ∧ c ≤ cu) (ht : tl ≤ t ∧ t ≤ tu)
    (hal : 0 ≤ al) (hbl : 0 ≤ bl) (hcl : 0 ≤ cl)
    (hau : au ≤ 1 / 2) (hbu : bu ≤ 1) (hcu : cu ≤ 1) (htu : tu ≤ 1 / 2) :
    min (limitValue q au bu cl tl) (limitValue q au bu cu tl) ≤ limitValue q a b c t ∧
      limitValue q a b c t ≤ max (limitValue q al bl cl tu) (limitValue q al bl cu tu) := by
  have ha0 := hal.trans ha.1
  have hb0 := hbl.trans hb.1
  have hc' : 0 ≤ c ∧ c ≤ 1 := ⟨hcl.trans hc.1, hc.2.trans hcu⟩
  have ht' := ht.1.trans (ht.2.trans htu)
  constructor
  · exact (limit_middle_endpoints hc.1 hc.2).1.trans
      ((limit_anti_left hq ha.2 ⟨hb0.trans hb.2, hbu⟩ hc' ht').trans
       ((limit_anti_middle hq hb.2 ⟨ha0, ha.2.trans hau⟩ hc' ht').trans
        (limit_mono_last ha0 hb0 hc'.1 ht.1)))
  · exact (limit_mono_last ha0 hb0 hc'.1 ht.2).trans
      ((limit_anti_left hq ha.1 ⟨hb0, hb.2.trans hbu⟩ hc' htu).trans
       ((limit_anti_middle hq hb.1 ⟨hal, ha.1.trans (ha.2.trans hau)⟩ hc' htu).trans
        (limit_middle_endpoints hc.1 hc.2).2))

private structure Box where
  a : Interval
  b : Interval
  c : Interval
  d : Interval

private inductive Axis where
  | a | b | c | d
  deriving DecidableEq

private def Box.get (B : Box) : Axis → Interval
  | .a => B.a
  | .b => B.b
  | .c => B.c
  | .d => B.d

private def Box.set (B : Box) (i : Axis) (I : Interval) : Box :=
  match i with
  | .a => { B with a := I }
  | .b => { B with b := I }
  | .c => { B with c := I }
  | .d => { B with d := I }

private theorem Box.get_set_same (B : Box) (i : Axis) (I : Interval) :
    (B.set i I).get i = I := by cases i <;> rfl

private theorem Box.get_set_other (B : Box) {i j : Axis} (h : j ≠ i) (I : Interval) :
    (B.set i I).get j = B.get j := by cases i <;> cases j <;> simp_all [Box.get, Box.set]

private def start : Box := ⟨⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩⟩

private def exponentAt (k e f g : ℕ) : Axis → ℕ
  | .a => k
  | .b => e
  | .c => f
  | .d => g

private def Box.Fits (B : Box) (k e f g : ℕ) : Prop :=
  ∀ i, (B.get i).Fits (exponentAt k e f g i)

private def Box.Good (B : Box) : Prop := ∀ i, (start.get i).lo ≤ (B.get i).lo

private def balanceEquation (q k e f g r : ℕ) : Prop :=
  moment 3 k * moment 5 e * moment q f * moment r g +
    geom 3 k * geom 5 e * geom q f * geom r g = 2 * (top 3 k * top 5 e * top q f * top r g)

private def narrowRange (q k e f g : ℕ) : Prop :=
  threshold ≤ limitValue q (ratio 3 k) (ratio 5 e) (ratio q f) (exponentRecip g) ∧
    limitValue q (ratio 3 k) (ratio 5 e) (ratio q f) (exponentRecip g) < 2

private def Valid (q : ℕ) (B : Box) : Prop :=
  B.Good → ∀ k e f g r, B.Fits k e f g → cutoff ≤ r → r.Prime →
    narrowRange q k e f g → balanceEquation q k e f g r → False

private def smallCut : Fraction := ⟨1999999999999999998, 1000000000000000000⟩

private def upperTest (q : ℕ) (B : Box) : Bool :=
  let a := seriesLow 3 B.a
  let b := seriesLow 5 B.b
  let t := avgHigh B.d
  (endpointValue q a b (seriesLow q B.c) t).lt smallCut &&
    (endpointValue q a b (seriesHigh q B.c) t).lt smallCut

private def lowerTest (q : ℕ) (B : Box) : Bool :=
  let a := seriesHigh 3 B.a
  let b := seriesHigh 5 B.b
  let t := avgLow B.d
  !(endpointValue q a b (seriesLow q B.c) t).lt (.whole 2) &&
    !(endpointValue q a b (seriesHigh q B.c) t).lt (.whole 2)

private theorem high_bound {m p j : ℕ} {I : Interval} (hm : 2 ≤ m) (hp : m ≤ p) (hj : j ≤ I.lo) :
    (seriesHigh p I).val ≤ euler m * exponentRecip j := by
  refine (seriesHigh_ideal I (hm.trans hp)).trans ?_
  exact mul_le_mul (euler_anti hm hp) (exponentRecip_anti hj)
    (by unfold exponentRecip; positivity) (euler_pos hm).le

private theorem endpointTests_sound {q : ℕ} {B : Box} (hq : 3 ≤ q)
    (test : upperTest q B = true ∨ lowerTest q B = true) : Valid q B := by
  intro good k e f g r fit _ _ narrow _
  have hq' : 2 ≤ q := by omega
  have h3 : 2 ≤ (3 : ℕ) := by decide
  have h5 : 2 ≤ (5 : ℕ) := by decide
  have fa : B.a.Fits k := fit .a
  have fb : B.b.Fits e := fit .b
  have fc : B.c.Fits f := fit .c
  have fd : B.d.Fits g := fit .d
  let al := seriesLow 3 B.a
  let au := seriesHigh 3 B.a
  let bl := seriesLow 5 B.b
  let bu := seriesHigh 5 B.b
  let cl := seriesLow q B.c
  let cu := seriesHigh q B.c
  let tl := avgLow B.d
  let tu := avgHigh B.d
  have ha : al.val ≤ ratio 3 k ∧ ratio 3 k ≤ au.val :=
    ⟨seriesLow_correct h3 fa, seriesHigh_correct h3 fa⟩
  have hb : bl.val ≤ ratio 5 e ∧ ratio 5 e ≤ bu.val :=
    ⟨seriesLow_correct h5 fb, seriesHigh_correct h5 fb⟩
  have hc : cl.val ≤ ratio q f ∧ ratio q f ≤ cu.val :=
    ⟨seriesLow_correct hq' fc, seriesHigh_correct hq' fc⟩
  have hal : 0 ≤ al.val := by unfold Fraction.val; positivity
  have hbl : 0 ≤ bl.val := by unfold Fraction.val; positivity
  have hcl : 0 ≤ cl.val := by unfold Fraction.val; positivity
  have hau : au.val ≤ 1 / 2 := by
    have H := high_bound h3 (le_refl 3) (show 2 ≤ B.a.lo from good .a)
    norm_num [euler, weight, exponentRecip] at H
    exact H
  have hbu : bu.val ≤ 1 := by
    have H := high_bound h3 (show 3 ≤ 5 by decide) (show 1 ≤ B.b.lo from good .b)
    norm_num [euler, weight, exponentRecip] at H
    linarith only [H]
  have hcu : cu.val ≤ 1 := by
    have H := high_bound h3 hq (show 1 ≤ B.c.lo from good .c)
    norm_num [euler, weight, exponentRecip] at H
    linarith only [H]
  have htu : tu.val ≤ 1 / 2 := by
    have H := exponentRecip_anti (show 1 ≤ B.d.lo from good .d)
    norm_num [exponentRecip] at H
    simpa [tu, avgHigh, Fraction.val] using H
  have encl := limit_enclosure hq' ha hb hc ⟨avgLow_correct fd, avgHigh_correct fd⟩
    hal hbl hcl hau hbu hcu htu
  have lt_upper {c : Fraction} (d : 0 < c.den) (v : c.val ≤ 1)
      (H : (endpointValue q al bl c tu).lt smallCut = true) :
      limitValue q al.val bl.val c.val tu.val < threshold := by
    have da : 0 < al.den := seriesLow_den _ h3
    have db : 0 < bl.den := seriesLow_den _ h5
    have dt : 0 < tu.den := avgHigh_den _
    have he := (Fraction.lt_correct (endpoint_den hq' da db d dt) (by decide : 0 < smallCut.den)).mp H
    rw [endpoint_val hq' da db d dt (by linarith only [ha.1, ha.2, hau]) (hb.1.trans (hb.2.trans hbu)) v] at he
    have eq : smallCut.val = threshold := by norm_num [smallCut, Fraction.val, threshold, cutoff]
    simpa only [eq] using he
  have ge_lower {c : Fraction} (d : 0 < c.den) (v : c.val ≤ 1)
      (H : (endpointValue q au bu c tl).lt (.whole 2) = false) :
      2 ≤ limitValue q au.val bu.val c.val tl.val := by
    have da : 0 < au.den := seriesHigh_den _ h3
    have db : 0 < bu.den := seriesHigh_den _ h5
    have dt : 0 < tl.den := avgLow_den _
    have he := (Fraction.lt_correct (endpoint_den hq' da db d dt) (by decide : 0 < (Fraction.whole 2).den))
    apply le_of_not_gt
    intro hx
    rw [endpoint_val hq' da db d dt (by linarith only [hau]) hbu v] at he
    have eq : (Fraction.whole 2).val = (2 : ℚ) := by norm_num [Fraction.whole, Fraction.val]
    rw [eq] at he
    have := he.mpr hx
    simp [H] at this
  have hcl1 : cl.val ≤ 1 := hc.1.trans (hc.2.trans hcu)
  rcases test with hu | hl
  · simp only [upperTest, Bool.and_eq_true] at hu
    exact (not_lt_of_ge narrow.1) (encl.2.trans_lt (max_lt
      (lt_upper (seriesLow_den _ hq') hcl1 hu.1) (lt_upper (seriesHigh_den _ hq') hcu hu.2)))
  · simp only [lowerTest, Bool.and_eq_true, Bool.not_eq_true'] at hl
    exact (not_le_of_gt narrow.2) ((le_min
      (ge_lower (seriesLow_den _ hq') hcl1 hl.1) (ge_lower (seriesHigh_den _ hq') hcu hl.2)).trans encl.1)

private def bisectAt (I : Interval) : ℕ := if I.hi == 0 then 2 * I.lo - 1 else (I.lo + I.hi) / 2

private def bisect (I : Interval) (upper : Bool) : Interval :=
  if upper then ⟨max I.lo (bisectAt I + 1), I.hi⟩ else ⟨I.lo, bisectAt I⟩

private def splitBox (B : Box) (i : Axis) (upper : Bool) : Box := B.set i (bisect (B.get i) upper)

private theorem good_split {B : Box} (h : B.Good) (i : Axis) (u : Bool) : (splitBox B i u).Good := by
  intro j
  change (start.get j).lo ≤ ((B.set i (bisect (B.get i) u)).get j).lo
  by_cases e : j = i
  · subst j
    rw [Box.get_set_same]
    exact (h i).trans (by cases u <;> simp [bisect])
  · rw [Box.get_set_other B e]
    exact h j

private theorem cover_split {B : Box} {k e f g : ℕ} (h : B.Fits k e f g) (i : Axis) :
    (splitBox B i false).Fits k e f g ∨ (splitBox B i true).Fits k e f g := by
  have fit (u : Bool) (hu : (bisect (B.get i) u).Fits (exponentAt k e f g i)) :
      (splitBox B i u).Fits k e f g := by
    intro j
    change ((B.set i (bisect (B.get i) u)).get j).Fits (exponentAt k e f g j)
    by_cases hj : j = i
    · subst j
      rwa [Box.get_set_same]
    · rw [Box.get_set_other B hj]
      exact h j
  by_cases hcut : exponentAt k e f g i ≤ bisectAt (B.get i)
  · exact Or.inl (fit _ ⟨(h i).1, Or.inr hcut⟩)
  · exact Or.inr (fit _ ⟨max_le (h i).1 (by omega), (h i).2⟩)

private theorem combine {q : ℕ} {B : Box} (i : Axis)
    (l : Valid q (splitBox B i false)) (u : Valid q (splitBox B i true)) : Valid q B := by
  intro good k e f g r fit hlarge hp narrow bal
  rcases cover_split fit i with hl | hu
  · exact l (good_split good i _) k e f g r hl hlarge hp narrow bal
  · exact u (good_split good i _) k e f g r hu hlarge hp narrow bal

private def singleton (B : Box) : Bool :=
  (B.a.lo == B.a.hi) && (B.b.lo == B.b.hi) && (B.c.lo == B.c.hi) && (B.d.lo == B.d.hi)

private theorem singleton_sound {q : ℕ} {B : Box} (hs : singleton B = true)
    (hx : exception q B.a.lo B.b.lo B.c.lo B.d.lo = true) : Valid q B := by
  intro good k e f g r fit hlarge hp _ bal
  simp [singleton, and_assoc] at hs
  have exp_eq {I : Interval} {x : ℕ} (hlo : 0 < I.lo) (heq : I.lo = I.hi) (hf : I.Fits x) :
      x = I.lo := by
    obtain ⟨low, high⟩ := hf
    rcases high with h0 | hi <;> omega
  have hk := exp_eq (show 0 < B.a.lo from lt_of_lt_of_le (by decide) (good .a)) hs.1 (fit .a)
  have he := exp_eq (show 0 < B.b.lo from good .b) hs.2.1 (fit .b)
  have hf := exp_eq (show 0 < B.c.lo from good .c) hs.2.2.1 (fit .c)
  have hg := exp_eq (show 0 < B.d.lo from good .d) hs.2.2.2 (fit .d)
  simp only [exponentAt] at hk he hf hg
  subst k e f g
  exact exception_excludes hp hlarge hx bal

private def score (I : Interval) (a b w : Fraction) : Fraction :=
  if I.lo == I.hi then .whole 0 else (b.sub a).mul w

private def pick (a b c d : Fraction) : Axis :=
  if a.lt b then
    if b.lt c then if c.lt d then .d else .c
    else if b.lt d then .d else .b
  else if a.lt c then if c.lt d then .d else .c
  else if a.lt d then .d else .a

private def chooseAxis (q : ℕ) (B : Box) : Axis :=
  let a := seriesHigh 3 B.a
  let b := seriesHigh 5 B.b
  let c := seriesHigh q B.c
  pick (score B.a (seriesLow 3 B.a) a ⟨1, 2⟩) (score B.b (seriesLow 5 B.b) b ⟨1, 4⟩)
    (score B.c (seriesLow q B.c) c ⟨1, q - 1⟩)
    (score B.d (avgLow B.d) (avgHigh B.d) (a.mul b |>.mul c))

private def withNat (n : ℕ) (next : ℕ → Bool) : Bool :=
  match n with
  | 0 => next 0
  | n + 1 => next (n + 1)

private def withBox (B : Box) (next : Box → Bool) : Bool :=
  withNat B.a.lo fun al => withNat B.a.hi fun ah =>
  withNat B.b.lo fun bl => withNat B.b.hi fun bh =>
  withNat B.c.lo fun cl => withNat B.c.hi fun ch =>
  withNat B.d.lo fun dl => withNat B.d.hi fun dh =>
    next ⟨⟨al, ah⟩, ⟨bl, bh⟩, ⟨cl, ch⟩, ⟨dl, dh⟩⟩

private theorem withNat_eq (n : ℕ) (next : ℕ → Bool) : withNat n next = next n := by cases n <;> rfl

private theorem withBox_eq (B : Box) (next : Box → Bool) : withBox B next = next B := by
  simp only [withBox, withNat_eq]

private def checked (q : ℕ) : ℕ → Box → Bool
  | 0, _ => false
  | fuel + 1, B =>
    if upperTest q B then true
    else if lowerTest q B then true
    else if singleton B then exception q B.a.lo B.b.lo B.c.lo B.d.lo
    else
      let i := chooseAxis q B
      withBox (splitBox B i false) (checked q fuel) && withBox (splitBox B i true) (checked q fuel)

private theorem checked_sound {q fuel : ℕ} {B : Box} (hq : 3 ≤ q) (h : checked q fuel B = true) :
    Valid q B := by
  induction fuel generalizing B with
  | zero => simp [checked] at h
  | succ fuel ih =>
    by_cases hu : upperTest q B = true
    · exact endpointTests_sound hq (Or.inl hu)
    by_cases hl : lowerTest q B = true
    · exact endpointTests_sound hq (Or.inr hl)
    by_cases hs : singleton B = true
    · rw [checked, if_neg hu, if_neg hl, if_pos hs] at h
      exact singleton_sound hs h
    · rw [checked, if_neg hu, if_neg hl, if_neg hs] at h
      simp only [withBox_eq, Bool.and_eq_true] at h
      exact combine (chooseAxis q B) (ih h.1) (ih h.2)

-- Each subbox is certified by endpoint inequalities or a residue obstruction.
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid7Part1 : Valid 7 ⟨⟨2, 3⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid7Part2 : Valid 7 ⟨⟨4, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid7Part3 : Valid 7 ⟨⟨4, 7⟩, ⟨2, 3⟩, ⟨1, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid7Part4 : Valid 7 ⟨⟨4, 7⟩, ⟨4, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid7Part5 : Valid 7 ⟨⟨4, 7⟩, ⟨4, 0⟩, ⟨2, 3⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid7Part6 : Valid 7 ⟨⟨4, 7⟩, ⟨4, 7⟩, ⟨4, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid7Part7 : Valid 7 ⟨⟨4, 5⟩, ⟨8, 0⟩, ⟨4, 7⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid7Part8 : Valid 7 ⟨⟨4, 5⟩, ⟨8, 15⟩, ⟨8, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid7Part9 : Valid 7 ⟨⟨4, 4⟩, ⟨16, 0⟩, ⟨8, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid7Part10 : Valid 7 ⟨⟨5, 5⟩, ⟨16, 0⟩, ⟨8, 15⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid7Part11 : Valid 7 ⟨⟨5, 5⟩, ⟨16, 31⟩, ⟨16, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid7Part12 : Valid 7 ⟨⟨5, 5⟩, ⟨32, 0⟩, ⟨16, 31⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid7Part13 : Valid 7 ⟨⟨5, 5⟩, ⟨32, 63⟩, ⟨32, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid7Part14 : Valid 7 ⟨⟨5, 5⟩, ⟨64, 0⟩, ⟨32, 63⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid7Part15 : Valid 7 ⟨⟨5, 5⟩, ⟨64, 127⟩, ⟨64, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid7Part16 : Valid 7 ⟨⟨5, 5⟩, ⟨128, 0⟩, ⟨64, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid7Part17 : Valid 7 ⟨⟨6, 7⟩, ⟨8, 0⟩, ⟨4, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid7Part18 : Valid 7 ⟨⟨8, 0⟩, ⟨2, 3⟩, ⟨1, 1⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid7Part19 : Valid 7 ⟨⟨8, 15⟩, ⟨2, 3⟩, ⟨2, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid7Part20 : Valid 7 ⟨⟨16, 0⟩, ⟨2, 3⟩, ⟨2, 3⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid7Part21 : Valid 7 ⟨⟨16, 31⟩, ⟨2, 3⟩, ⟨4, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid7Part22 : Valid 7 ⟨⟨32, 0⟩, ⟨2, 3⟩, ⟨4, 7⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid7Part23 : Valid 7 ⟨⟨32, 63⟩, ⟨2, 2⟩, ⟨8, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid7Part24 : Valid 7 ⟨⟨64, 0⟩, ⟨2, 2⟩, ⟨8, 15⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid7Part25 : Valid 7 ⟨⟨64, 127⟩, ⟨2, 2⟩, ⟨16, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid7Part26 : Valid 7 ⟨⟨128, 0⟩, ⟨2, 2⟩, ⟨16, 31⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid7Part27 : Valid 7 ⟨⟨128, 0⟩, ⟨2, 2⟩, ⟨32, 63⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid7Part28 : Valid 7 ⟨⟨128, 255⟩, ⟨2, 2⟩, ⟨64, 127⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid7Part29 : Valid 7 ⟨⟨128, 191⟩, ⟨2, 2⟩, ⟨128, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid7Part30 : Valid 7 ⟨⟨192, 255⟩, ⟨2, 2⟩, ⟨128, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid7Part31 : Valid 7 ⟨⟨256, 0⟩, ⟨2, 2⟩, ⟨64, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid7Part32 : Valid 7 ⟨⟨32, 0⟩, ⟨3, 3⟩, ⟨8, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid7Part33 : Valid 7 ⟨⟨8, 15⟩, ⟨4, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid7Part34 : Valid 7 ⟨⟨16, 0⟩, ⟨4, 7⟩, ⟨1, 1⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid7Part35 : Valid 7 ⟨⟨16, 31⟩, ⟨8, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid7Part36 : Valid 7 ⟨⟨32, 0⟩, ⟨8, 15⟩, ⟨1, 1⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid7Part37 : Valid 7 ⟨⟨32, 63⟩, ⟨16, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid7Part38 : Valid 7 ⟨⟨64, 0⟩, ⟨16, 31⟩, ⟨1, 1⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid7Part39 : Valid 7 ⟨⟨64, 127⟩, ⟨32, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid7Part40 : Valid 7 ⟨⟨128, 0⟩, ⟨32, 63⟩, ⟨1, 1⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid7Part41 : Valid 7 ⟨⟨128, 255⟩, ⟨64, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid7Part42 : Valid 7 ⟨⟨256, 0⟩, ⟨64, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid7Part43 : Valid 7 ⟨⟨8, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid7 : Valid 7 start :=
  combine .a
    valid7Part1
    (combine .b
      valid7Part2
      (combine .a
        (combine .b
          valid7Part3
          (combine .c
            valid7Part4
            (combine .c
              valid7Part5
              (combine .b
                valid7Part6
                (combine .a
                  (combine .c
                    valid7Part7
                    (combine .b
                      valid7Part8
                      (combine .a
                        valid7Part9
                        (combine .c
                          valid7Part10
                          (combine .b
                            valid7Part11
                            (combine .c
                              valid7Part12
                              (combine .b
                                valid7Part13
                                (combine .c
                                  valid7Part14
                                  (combine .b
                                    valid7Part15
                                    valid7Part16)))))))))
                  valid7Part17)))))
        (combine .b
          (combine .c
            valid7Part18
            (combine .a
              valid7Part19
              (combine .c
                valid7Part20
                (combine .a
                  valid7Part21
                  (combine .c
                    valid7Part22
                    (combine .b
                      (combine .a
                        valid7Part23
                        (combine .c
                          valid7Part24
                          (combine .a
                            valid7Part25
                            (combine .c
                              valid7Part26
                              (combine .c
                                valid7Part27
                                (combine .a
                                  (combine .c
                                    valid7Part28
                                    (combine .a
                                      valid7Part29
                                      valid7Part30))
                                  valid7Part31))))))
                      valid7Part32))))))
          (combine .c
            (combine .a
              valid7Part33
              (combine .b
                valid7Part34
                (combine .a
                  valid7Part35
                  (combine .b
                    valid7Part36
                    (combine .a
                      valid7Part37
                      (combine .b
                        valid7Part38
                        (combine .a
                          valid7Part39
                          (combine .b
                            valid7Part40
                            (combine .a
                              valid7Part41
                              valid7Part42)))))))))
            valid7Part43))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid11Part1 : Valid 11 ⟨⟨2, 3⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid11Part2 : Valid 11 ⟨⟨4, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid11Part3 : Valid 11 ⟨⟨4, 7⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid11Part4 : Valid 11 ⟨⟨8, 0⟩, ⟨2, 3⟩, ⟨1, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid11Part5 : Valid 11 ⟨⟨8, 15⟩, ⟨4, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid11Part6 : Valid 11 ⟨⟨16, 0⟩, ⟨4, 7⟩, ⟨1, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid11Part7 : Valid 11 ⟨⟨16, 0⟩, ⟨8, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid11Part8 : Valid 11 ⟨⟨16, 31⟩, ⟨8, 0⟩, ⟨2, 3⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid11Part9 : Valid 11 ⟨⟨16, 31⟩, ⟨8, 15⟩, ⟨4, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid11Part10 : Valid 11 ⟨⟨16, 31⟩, ⟨16, 0⟩, ⟨4, 7⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid11Part11 : Valid 11 ⟨⟨16, 23⟩, ⟨16, 31⟩, ⟨8, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid11Part12 : Valid 11 ⟨⟨16, 19⟩, ⟨32, 0⟩, ⟨8, 15⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid11Part13 : Valid 11 ⟨⟨16, 19⟩, ⟨32, 63⟩, ⟨16, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid11Part14 : Valid 11 ⟨⟨16, 17⟩, ⟨64, 0⟩, ⟨16, 31⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid11Part15 : Valid 11 ⟨⟨16, 17⟩, ⟨64, 127⟩, ⟨32, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid11Part16 : Valid 11 ⟨⟨16, 17⟩, ⟨128, 0⟩, ⟨32, 63⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid11Part17 : Valid 11 ⟨⟨16, 16⟩, ⟨128, 255⟩, ⟨64, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid11Part18 : Valid 11 ⟨⟨16, 16⟩, ⟨256, 0⟩, ⟨64, 127⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid11Part19 : Valid 11 ⟨⟨16, 16⟩, ⟨256, 511⟩, ⟨128, 255⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid11Part20 : Valid 11 ⟨⟨16, 16⟩, ⟨256, 383⟩, ⟨256, 511⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid11Part21 : Valid 11 ⟨⟨16, 16⟩, ⟨256, 383⟩, ⟨512, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid11Part22 : Valid 11 ⟨⟨16, 16⟩, ⟨384, 511⟩, ⟨256, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid11Part23 : Valid 11 ⟨⟨16, 16⟩, ⟨512, 0⟩, ⟨128, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid11Part24 : Valid 11 ⟨⟨17, 17⟩, ⟨128, 0⟩, ⟨64, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid11Part25 : Valid 11 ⟨⟨18, 19⟩, ⟨64, 0⟩, ⟨16, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid11Part26 : Valid 11 ⟨⟨20, 23⟩, ⟨32, 0⟩, ⟨8, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid11Part27 : Valid 11 ⟨⟨24, 31⟩, ⟨16, 0⟩, ⟨8, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid11Part28 : Valid 11 ⟨⟨32, 0⟩, ⟨8, 15⟩, ⟨2, 3⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid11Part29 : Valid 11 ⟨⟨32, 63⟩, ⟨16, 0⟩, ⟨2, 3⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid11Part30 : Valid 11 ⟨⟨64, 0⟩, ⟨16, 31⟩, ⟨2, 3⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid11Part31 : Valid 11 ⟨⟨64, 127⟩, ⟨32, 0⟩, ⟨2, 3⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid11Part32 : Valid 11 ⟨⟨128, 0⟩, ⟨32, 0⟩, ⟨2, 3⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid11Part33 : Valid 11 ⟨⟨32, 63⟩, ⟨8, 15⟩, ⟨4, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid11Part34 : Valid 11 ⟨⟨64, 0⟩, ⟨8, 15⟩, ⟨4, 7⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid11Part35 : Valid 11 ⟨⟨64, 0⟩, ⟨8, 11⟩, ⟨8, 15⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid11Part36 : Valid 11 ⟨⟨64, 127⟩, ⟨8, 11⟩, ⟨16, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid11Part37 : Valid 11 ⟨⟨128, 0⟩, ⟨8, 9⟩, ⟨16, 31⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid11Part38 : Valid 11 ⟨⟨128, 255⟩, ⟨8, 9⟩, ⟨32, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid11Part39 : Valid 11 ⟨⟨256, 0⟩, ⟨8, 9⟩, ⟨32, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid11Part40 : Valid 11 ⟨⟨128, 0⟩, ⟨10, 11⟩, ⟨16, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid11Part41 : Valid 11 ⟨⟨64, 0⟩, ⟨12, 15⟩, ⟨8, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid11Part42 : Valid 11 ⟨⟨32, 63⟩, ⟨16, 0⟩, ⟨4, 7⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid11Part43 : Valid 11 ⟨⟨32, 63⟩, ⟨16, 0⟩, ⟨8, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid11Part44 : Valid 11 ⟨⟨64, 0⟩, ⟨16, 0⟩, ⟨4, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid11 : Valid 11 start :=
  combine .a
    valid11Part1
    (combine .b
      valid11Part2
      (combine .a
        valid11Part3
        (combine .b
          valid11Part4
          (combine .a
            valid11Part5
            (combine .b
              valid11Part6
              (combine .c
                valid11Part7
                (combine .a
                  (combine .c
                    valid11Part8
                    (combine .b
                      valid11Part9
                      (combine .c
                        valid11Part10
                        (combine .a
                          (combine .b
                            valid11Part11
                            (combine .a
                              (combine .c
                                valid11Part12
                                (combine .b
                                  valid11Part13
                                  (combine .a
                                    (combine .c
                                      valid11Part14
                                      (combine .b
                                        valid11Part15
                                        (combine .c
                                          valid11Part16
                                          (combine .a
                                            (combine .b
                                              valid11Part17
                                              (combine .c
                                                valid11Part18
                                                (combine .b
                                                  (combine .c
                                                    valid11Part19
                                                    (combine .b
                                                      (combine .c
                                                        valid11Part20
                                                        valid11Part21)
                                                      valid11Part22))
                                                  valid11Part23)))
                                            valid11Part24))))
                                    valid11Part25)))
                              valid11Part26))
                          valid11Part27))))
                  (combine .c
                    (combine .b
                      valid11Part28
                      (combine .a
                        valid11Part29
                        (combine .b
                          valid11Part30
                          (combine .a
                            valid11Part31
                            valid11Part32))))
                    (combine .b
                      (combine .a
                        valid11Part33
                        (combine .c
                          valid11Part34
                          (combine .b
                            (combine .c
                              valid11Part35
                              (combine .a
                                valid11Part36
                                (combine .b
                                  (combine .c
                                    valid11Part37
                                    (combine .a
                                      valid11Part38
                                      valid11Part39))
                                  valid11Part40)))
                            valid11Part41)))
                      (combine .a
                        (combine .c
                          valid11Part42
                          valid11Part43)
                        valid11Part44))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part1 : Valid 13 ⟨⟨2, 3⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part2 : Valid 13 ⟨⟨4, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part3 : Valid 13 ⟨⟨4, 7⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part4 : Valid 13 ⟨⟨8, 0⟩, ⟨2, 3⟩, ⟨1, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part5 : Valid 13 ⟨⟨8, 15⟩, ⟨4, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part6 : Valid 13 ⟨⟨16, 0⟩, ⟨4, 7⟩, ⟨1, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part7 : Valid 13 ⟨⟨16, 0⟩, ⟨8, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part8 : Valid 13 ⟨⟨16, 31⟩, ⟨8, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part9 : Valid 13 ⟨⟨32, 0⟩, ⟨8, 15⟩, ⟨2, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part10 : Valid 13 ⟨⟨32, 0⟩, ⟨16, 0⟩, ⟨2, 3⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part11 : Valid 13 ⟨⟨32, 63⟩, ⟨16, 31⟩, ⟨4, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part12 : Valid 13 ⟨⟨32, 63⟩, ⟨32, 0⟩, ⟨4, 7⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part13 : Valid 13 ⟨⟨32, 47⟩, ⟨32, 0⟩, ⟨8, 15⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part14 : Valid 13 ⟨⟨32, 47⟩, ⟨32, 63⟩, ⟨16, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part15 : Valid 13 ⟨⟨32, 39⟩, ⟨64, 0⟩, ⟨16, 31⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part16 : Valid 13 ⟨⟨32, 39⟩, ⟨64, 127⟩, ⟨32, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part17 : Valid 13 ⟨⟨32, 35⟩, ⟨128, 0⟩, ⟨32, 63⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part18 : Valid 13 ⟨⟨32, 35⟩, ⟨128, 255⟩, ⟨64, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part19 : Valid 13 ⟨⟨32, 33⟩, ⟨256, 0⟩, ⟨64, 127⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part20 : Valid 13 ⟨⟨32, 33⟩, ⟨256, 511⟩, ⟨128, 255⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part21 : Valid 13 ⟨⟨32, 32⟩, ⟨256, 511⟩, ⟨256, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part22 : Valid 13 ⟨⟨33, 33⟩, ⟨256, 383⟩, ⟨256, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part23 : Valid 13 ⟨⟨33, 33⟩, ⟨384, 511⟩, ⟨256, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part24 : Valid 13 ⟨⟨32, 33⟩, ⟨512, 0⟩, ⟨128, 255⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part25 : Valid 13 ⟨⟨32, 32⟩, ⟨512, 1023⟩, ⟨256, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part26 : Valid 13 ⟨⟨32, 32⟩, ⟨1024, 2047⟩, ⟨256, 511⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part27 : Valid 13 ⟨⟨32, 32⟩, ⟨2048, 0⟩, ⟨256, 383⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part28 : Valid 13 ⟨⟨32, 32⟩, ⟨2048, 4095⟩, ⟨384, 511⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part29 : Valid 13 ⟨⟨32, 32⟩, ⟨4096, 0⟩, ⟨384, 511⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part30 : Valid 13 ⟨⟨32, 32⟩, ⟨1024, 2047⟩, ⟨512, 1023⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part31 : Valid 13 ⟨⟨32, 32⟩, ⟨1024, 1279⟩, ⟨1024, 2047⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part32 : Valid 13 ⟨⟨32, 32⟩, ⟨1024, 1151⟩, ⟨2048, 4095⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part33 : Valid 13 ⟨⟨32, 32⟩, ⟨1024, 1087⟩, ⟨4096, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part34 : Valid 13 ⟨⟨32, 32⟩, ⟨1088, 1151⟩, ⟨4096, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part35 : Valid 13 ⟨⟨32, 32⟩, ⟨1152, 1279⟩, ⟨2048, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part36 : Valid 13 ⟨⟨32, 32⟩, ⟨1280, 1535⟩, ⟨1024, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part37 : Valid 13 ⟨⟨32, 32⟩, ⟨1536, 2047⟩, ⟨1024, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part38 : Valid 13 ⟨⟨32, 32⟩, ⟨2048, 0⟩, ⟨512, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part39 : Valid 13 ⟨⟨33, 33⟩, ⟨512, 0⟩, ⟨256, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part40 : Valid 13 ⟨⟨34, 35⟩, ⟨256, 0⟩, ⟨64, 127⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part41 : Valid 13 ⟨⟨34, 35⟩, ⟨256, 0⟩, ⟨128, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part42 : Valid 13 ⟨⟨36, 39⟩, ⟨128, 0⟩, ⟨32, 63⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part43 : Valid 13 ⟨⟨36, 39⟩, ⟨128, 255⟩, ⟨64, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part44 : Valid 13 ⟨⟨36, 39⟩, ⟨256, 0⟩, ⟨64, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part45 : Valid 13 ⟨⟨40, 47⟩, ⟨64, 0⟩, ⟨16, 31⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part46 : Valid 13 ⟨⟨40, 47⟩, ⟨64, 127⟩, ⟨32, 63⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part47 : Valid 13 ⟨⟨40, 43⟩, ⟨64, 127⟩, ⟨64, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part48 : Valid 13 ⟨⟨44, 47⟩, ⟨64, 127⟩, ⟨64, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part49 : Valid 13 ⟨⟨40, 47⟩, ⟨128, 0⟩, ⟨32, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part50 : Valid 13 ⟨⟨48, 63⟩, ⟨32, 0⟩, ⟨8, 15⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part51 : Valid 13 ⟨⟨48, 63⟩, ⟨32, 63⟩, ⟨16, 31⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part52 : Valid 13 ⟨⟨48, 55⟩, ⟨32, 47⟩, ⟨32, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part53 : Valid 13 ⟨⟨56, 63⟩, ⟨32, 47⟩, ⟨32, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part54 : Valid 13 ⟨⟨48, 63⟩, ⟨48, 63⟩, ⟨32, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part55 : Valid 13 ⟨⟨48, 63⟩, ⟨64, 0⟩, ⟨16, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part56 : Valid 13 ⟨⟨64, 0⟩, ⟨16, 31⟩, ⟨4, 7⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part57 : Valid 13 ⟨⟨64, 127⟩, ⟨16, 31⟩, ⟨8, 15⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part58 : Valid 13 ⟨⟨64, 127⟩, ⟨16, 23⟩, ⟨16, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part59 : Valid 13 ⟨⟨64, 95⟩, ⟨24, 31⟩, ⟨16, 31⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part60 : Valid 13 ⟨⟨64, 79⟩, ⟨24, 31⟩, ⟨32, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part61 : Valid 13 ⟨⟨80, 95⟩, ⟨24, 31⟩, ⟨32, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part62 : Valid 13 ⟨⟨96, 127⟩, ⟨24, 31⟩, ⟨16, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part63 : Valid 13 ⟨⟨128, 0⟩, ⟨16, 31⟩, ⟨8, 15⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part64 : Valid 13 ⟨⟨128, 255⟩, ⟨16, 19⟩, ⟨16, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part65 : Valid 13 ⟨⟨128, 255⟩, ⟨20, 23⟩, ⟨16, 31⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part66 : Valid 13 ⟨⟨128, 191⟩, ⟨20, 23⟩, ⟨32, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part67 : Valid 13 ⟨⟨192, 255⟩, ⟨20, 23⟩, ⟨32, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part68 : Valid 13 ⟨⟨256, 0⟩, ⟨16, 19⟩, ⟨16, 31⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part69 : Valid 13 ⟨⟨256, 511⟩, ⟨16, 17⟩, ⟨32, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part70 : Valid 13 ⟨⟨256, 511⟩, ⟨18, 19⟩, ⟨32, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part71 : Valid 13 ⟨⟨512, 0⟩, ⟨16, 17⟩, ⟨32, 63⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part72 : Valid 13 ⟨⟨512, 1023⟩, ⟨16, 17⟩, ⟨64, 127⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part73 : Valid 13 ⟨⟨512, 767⟩, ⟨16, 16⟩, ⟨128, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part74 : Valid 13 ⟨⟨768, 1023⟩, ⟨16, 16⟩, ⟨128, 255⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part75 : Valid 13 ⟨⟨768, 1023⟩, ⟨16, 16⟩, ⟨256, 511⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part76 : Valid 13 ⟨⟨768, 1023⟩, ⟨16, 16⟩, ⟨512, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part77 : Valid 13 ⟨⟨512, 1023⟩, ⟨17, 17⟩, ⟨128, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part78 : Valid 13 ⟨⟨1024, 0⟩, ⟨16, 17⟩, ⟨64, 127⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part79 : Valid 13 ⟨⟨1024, 2047⟩, ⟨16, 16⟩, ⟨128, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part80 : Valid 13 ⟨⟨2048, 0⟩, ⟨16, 16⟩, ⟨128, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part81 : Valid 13 ⟨⟨1024, 0⟩, ⟨17, 17⟩, ⟨128, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part82 : Valid 13 ⟨⟨512, 0⟩, ⟨18, 19⟩, ⟨32, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part83 : Valid 13 ⟨⟨256, 0⟩, ⟨20, 23⟩, ⟨16, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part84 : Valid 13 ⟨⟨128, 0⟩, ⟨24, 31⟩, ⟨16, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part85 : Valid 13 ⟨⟨64, 127⟩, ⟨32, 0⟩, ⟨4, 7⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part86 : Valid 13 ⟨⟨128, 0⟩, ⟨32, 63⟩, ⟨4, 7⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part87 : Valid 13 ⟨⟨128, 255⟩, ⟨64, 0⟩, ⟨4, 5⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part88 : Valid 13 ⟨⟨256, 0⟩, ⟨64, 127⟩, ⟨4, 5⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part89 : Valid 13 ⟨⟨256, 0⟩, ⟨128, 0⟩, ⟨4, 4⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part90 : Valid 13 ⟨⟨256, 511⟩, ⟨128, 255⟩, ⟨5, 5⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part91 : Valid 13 ⟨⟨256, 383⟩, ⟨256, 511⟩, ⟨5, 5⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part92 : Valid 13 ⟨⟨256, 319⟩, ⟨512, 0⟩, ⟨5, 5⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part93 : Valid 13 ⟨⟨320, 383⟩, ⟨512, 1023⟩, ⟨5, 5⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part94 : Valid 13 ⟨⟨320, 351⟩, ⟨1024, 0⟩, ⟨5, 5⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part95 : Valid 13 ⟨⟨352, 383⟩, ⟨1024, 0⟩, ⟨5, 5⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part96 : Valid 13 ⟨⟨384, 511⟩, ⟨256, 0⟩, ⟨5, 5⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part97 : Valid 13 ⟨⟨512, 1023⟩, ⟨128, 255⟩, ⟨5, 5⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part98 : Valid 13 ⟨⟨1024, 0⟩, ⟨128, 191⟩, ⟨5, 5⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part99 : Valid 13 ⟨⟨1024, 0⟩, ⟨192, 255⟩, ⟨5, 5⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part100 : Valid 13 ⟨⟨512, 0⟩, ⟨256, 0⟩, ⟨5, 5⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part101 : Valid 13 ⟨⟨128, 255⟩, ⟨64, 127⟩, ⟨6, 7⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part102 : Valid 13 ⟨⟨128, 191⟩, ⟨128, 0⟩, ⟨6, 7⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part103 : Valid 13 ⟨⟨192, 255⟩, ⟨128, 0⟩, ⟨6, 7⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part104 : Valid 13 ⟨⟨256, 511⟩, ⟨64, 127⟩, ⟨6, 7⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part105 : Valid 13 ⟨⟨512, 0⟩, ⟨64, 127⟩, ⟨6, 7⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part106 : Valid 13 ⟨⟨256, 0⟩, ⟨128, 0⟩, ⟨6, 7⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part107 : Valid 13 ⟨⟨64, 127⟩, ⟨32, 63⟩, ⟨8, 15⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part108 : Valid 13 ⟨⟨64, 95⟩, ⟨64, 127⟩, ⟨8, 15⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part109 : Valid 13 ⟨⟨64, 95⟩, ⟨128, 0⟩, ⟨8, 15⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part110 : Valid 13 ⟨⟨96, 127⟩, ⟨64, 0⟩, ⟨8, 15⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part111 : Valid 13 ⟨⟨64, 95⟩, ⟨32, 63⟩, ⟨16, 31⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part112 : Valid 13 ⟨⟨64, 95⟩, ⟨32, 63⟩, ⟨32, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part113 : Valid 13 ⟨⟨96, 127⟩, ⟨32, 63⟩, ⟨16, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part114 : Valid 13 ⟨⟨64, 127⟩, ⟨64, 0⟩, ⟨16, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part115 : Valid 13 ⟨⟨128, 255⟩, ⟨32, 63⟩, ⟨8, 15⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part116 : Valid 13 ⟨⟨256, 0⟩, ⟨32, 63⟩, ⟨8, 15⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part117 : Valid 13 ⟨⟨128, 0⟩, ⟨64, 0⟩, ⟨8, 15⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13Part118 : Valid 13 ⟨⟨128, 0⟩, ⟨32, 0⟩, ⟨16, 0⟩, ⟨1, 0⟩⟩ :=
  checked_sound (fuel := 110) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid13 : Valid 13 start :=
  combine .a
    valid13Part1
    (combine .b
      valid13Part2
      (combine .a
        valid13Part3
        (combine .b
          valid13Part4
          (combine .a
            valid13Part5
            (combine .b
              valid13Part6
              (combine .c
                valid13Part7
                (combine .a
                  valid13Part8
                  (combine .b
                    valid13Part9
                    (combine .c
                      valid13Part10
                      (combine .a
                        (combine .b
                          valid13Part11
                          (combine .c
                            valid13Part12
                            (combine .a
                              (combine .c
                                valid13Part13
                                (combine .b
                                  valid13Part14
                                  (combine .a
                                    (combine .c
                                      valid13Part15
                                      (combine .b
                                        valid13Part16
                                        (combine .a
                                          (combine .c
                                            valid13Part17
                                            (combine .b
                                              valid13Part18
                                              (combine .a
                                                (combine .c
                                                  valid13Part19
                                                  (combine .b
                                                    (combine .c
                                                      valid13Part20
                                                      (combine .a
                                                        valid13Part21
                                                        (combine .b
                                                          valid13Part22
                                                          valid13Part23)))
                                                    (combine .c
                                                      valid13Part24
                                                      (combine .a
                                                        (combine .b
                                                          valid13Part25
                                                          (combine .c
                                                            (combine .b
                                                              valid13Part26
                                                              (combine .c
                                                                valid13Part27
                                                                (combine .b
                                                                  valid13Part28
                                                                  valid13Part29)))
                                                            (combine .b
                                                              (combine .c
                                                                valid13Part30
                                                                (combine .b
                                                                  (combine .b
                                                                    (combine .c
                                                                      valid13Part31
                                                                      (combine .b
                                                                        (combine .c
                                                                          valid13Part32
                                                                          (combine .b
                                                                            valid13Part33
                                                                            valid13Part34))
                                                                        valid13Part35))
                                                                    valid13Part36)
                                                                  valid13Part37))
                                                              valid13Part38)))
                                                        valid13Part39))))
                                                (combine .c
                                                  valid13Part40
                                                  valid13Part41))))
                                          (combine .c
                                            valid13Part42
                                            (combine .b
                                              valid13Part43
                                              valid13Part44)))))
                                    (combine .c
                                      valid13Part45
                                      (combine .b
                                        (combine .c
                                          valid13Part46
                                          (combine .a
                                            valid13Part47
                                            valid13Part48))
                                        valid13Part49)))))
                              (combine .c
                                valid13Part50
                                (combine .b
                                  (combine .c
                                    valid13Part51
                                    (combine .b
                                      (combine .a
                                        valid13Part52
                                        valid13Part53)
                                      valid13Part54))
                                  valid13Part55)))))
                        (combine .b
                          (combine .c
                            valid13Part56
                            (combine .a
                              (combine .c
                                valid13Part57
                                (combine .b
                                  valid13Part58
                                  (combine .a
                                    (combine .c
                                      valid13Part59
                                      (combine .a
                                        valid13Part60
                                        valid13Part61))
                                    valid13Part62)))
                              (combine .c
                                valid13Part63
                                (combine .b
                                  (combine .a
                                    (combine .b
                                      valid13Part64
                                      (combine .c
                                        valid13Part65
                                        (combine .a
                                          valid13Part66
                                          valid13Part67)))
                                    (combine .b
                                      (combine .c
                                        valid13Part68
                                        (combine .a
                                          (combine .b
                                            valid13Part69
                                            valid13Part70)
                                          (combine .b
                                            (combine .c
                                              valid13Part71
                                              (combine .a
                                                (combine .c
                                                  valid13Part72
                                                  (combine .b
                                                    (combine .a
                                                      valid13Part73
                                                      (combine .c
                                                        valid13Part74
                                                        (combine .c
                                                          valid13Part75
                                                          valid13Part76)))
                                                    valid13Part77))
                                                (combine .c
                                                  valid13Part78
                                                  (combine .b
                                                    (combine .a
                                                      valid13Part79
                                                      valid13Part80)
                                                    valid13Part81))))
                                            valid13Part82)))
                                      valid13Part83))
                                  valid13Part84))))
                          (combine .c
                            (combine .a
                              valid13Part85
                              (combine .b
                                valid13Part86
                                (combine .c
                                  (combine .a
                                    valid13Part87
                                    (combine .b
                                      valid13Part88
                                      (combine .c
                                        valid13Part89
                                        (combine .a
                                          (combine .b
                                            valid13Part90
                                            (combine .a
                                              (combine .b
                                                valid13Part91
                                                (combine .a
                                                  valid13Part92
                                                  (combine .b
                                                    valid13Part93
                                                    (combine .a
                                                      valid13Part94
                                                      valid13Part95))))
                                              valid13Part96))
                                          (combine .b
                                            (combine .a
                                              valid13Part97
                                              (combine .b
                                                valid13Part98
                                                valid13Part99))
                                            valid13Part100)))))
                                  (combine .a
                                    (combine .b
                                      valid13Part101
                                      (combine .a
                                        valid13Part102
                                        valid13Part103))
                                    (combine .b
                                      (combine .a
                                        valid13Part104
                                        valid13Part105)
                                      valid13Part106)))))
                            (combine .a
                              (combine .c
                                (combine .b
                                  valid13Part107
                                  (combine .a
                                    (combine .b
                                      valid13Part108
                                      valid13Part109)
                                    valid13Part110))
                                (combine .b
                                  (combine .a
                                    (combine .c
                                      valid13Part111
                                      valid13Part112)
                                    valid13Part113)
                                  valid13Part114))
                              (combine .c
                                (combine .b
                                  (combine .a
                                    valid13Part115
                                    valid13Part116)
                                  valid13Part117)
                                valid13Part118))))))))))))))

end A245212Support

open A245212Support in
theorem OMA.solution : OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro k p q r e f g hk hp hq hr hp5 hpq hqr he hf hg n heq
  have h := balance hp hq hr hp5 hpq hqr heq
  have hnorm := normalized hp5 hpq hqr h
  have hEuler := euler_product hp5 hpq hqr he hf hg hnorm
  obtain ⟨hpCases, hqBound⟩ := first_two hp hp5 hpq hqr hEuler
  refine ⟨by simpa using hpCases, hqBound, ?_⟩
  change r < cutoff
  by_contra! hrLarge
  obtain ⟨rfl, hqCases⟩ := large_prefix hq hpq hrLarge hpCases hEuler
  have narrow := large_bounds (by omega : 3 ≤ q) hrLarge hg (by omega : 1 ≤ k) he hf hnorm
  have startGood : start.Good := fun _ => le_rfl
  have startFits : start.Fits k e f g := by
    intro i
    cases i
    · exact ⟨hk, Or.inl rfl⟩
    · exact ⟨he, Or.inl rfl⟩
    · exact ⟨hf, Or.inl rfl⟩
    · exact ⟨hg, Or.inl rfl⟩
  have valid : Valid q start := by
    rcases hqCases with rfl | rfl | rfl
    · exact valid7
    · exact valid11
    · exact valid13
  exact valid startGood k e f g r startFits hrLarge hr narrow h
