import OMAReductions.R_OeisA63880_unique_primitive_108_R1

/-!
A primitive term with three prime factors would be a product of three prime powers,
each of exponent at least two. We exclude the divisor-sum equation for that product.
The organization follows the reduction by @Alewawa and the geometric sum identities
in the parent reduction by @PanPapag.
-/

open OeisA63880
open scoped ArithmeticFunction.sigma

namespace A063880Three

open OMA.R_OeisA63880_unique_primitive_108_R1 (sigma_geom)

private def localRatio (p x : ℚ) : ℚ := (p * x - 1) / ((p - 1) * (x + 1))

private theorem ratio_mono {p x y : ℚ} (hp : 1 < p) (hx : 0 ≤ x) (hxy : x ≤ y) :
    localRatio p x ≤ localRatio p y := by
  have hy := hx.trans hxy
  have h := mul_nonneg (show 0 ≤ p + 1 by linarith) (sub_nonneg.mpr hxy)
  have h' := mul_nonneg (sub_nonneg.mpr hp.le) h
  unfold localRatio
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  linarith only [h']

private theorem ratio_limit {p k x : ℚ} (hk : 1 < k) (hp : k ≤ p) (hx : 0 ≤ x) :
    localRatio p x ≤ k / (k - 1) := by
  have hp' : 1 < p := hk.trans_le hp
  unfold localRatio
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have h := mul_nonneg (sub_nonneg.mpr hp) hx
  have h' := mul_nonneg (show 0 ≤ k by linarith) (show 0 ≤ p - 1 by linarith)
  linarith only [h, h', hk]

private theorem ratio_one_lt {p x : ℚ} (hp : 2 ≤ p) (hx : p ^ 2 ≤ x) :
    1 < localRatio p x := by
  have hp' : 1 < p := by linarith
  have hx' : 0 ≤ x := (sq_nonneg p).trans hx
  unfold localRatio
  apply (lt_div_iff₀ (by positivity)).2
  have h := mul_pos (show 0 < p - 1 by linarith) (show 0 < p by linarith)
  nlinarith only [h, hx]

private theorem castRatio {p : ℕ} (hp : p.Prime) (a : ℕ) :
    localRatio p ((p : ℚ) ^ a) = (σ 1 (p ^ a) : ℚ) / ((p : ℚ) ^ a + 1) := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  have hx : 0 ≤ (p : ℚ) ^ a := by positivity
  have h := sigma_geom (a := a) hp
  have h' : (σ 1 (p ^ a) : ℚ) * p + 1 =
      (σ 1 (p ^ a) : ℚ) + p * (p : ℚ) ^ a := by exact_mod_cast h
  unfold localRatio
  apply (div_eq_div_iff (by positivity) (by positivity)).2
  linear_combination -((p : ℚ) ^ a + 1) * h'

private theorem ratioEquation {p q r a b c : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (h : σ 1 (p ^ a) * σ 1 (q ^ b) * σ 1 (r ^ c) =
      2 * ((p ^ a + 1) * (q ^ b + 1) * (r ^ c + 1))) :
    localRatio p ((p : ℚ) ^ a) * localRatio q ((q : ℚ) ^ b) *
      localRatio r ((r : ℚ) ^ c) = 2 := by
  rw [castRatio hp, castRatio hq, castRatio hr, div_mul_div_comm, div_mul_div_comm]
  apply (div_eq_iff (by positivity)).2
  exact_mod_cast h

private theorem powerLower {p : ℚ} (hp : 1 ≤ p) {a b : ℕ} (hab : a ≤ b) :
    localRatio p (p ^ a) ≤ localRatio p (p ^ b) := by
  rcases hp.eq_or_lt with h | h
  · subst p
    simp
  exact ratio_mono h (by positivity) (pow_le_pow_right₀ hp hab)

private theorem three_upper {u v w U V W : ℚ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (h : u * v * w = 2) (hU : u ≤ U) (hV : v ≤ V) (hW : w ≤ W) (hlt : U * V * W < 2) :
    False :=
  (not_lt_of_ge (h ▸ mul_le_mul (mul_le_mul hU hV hv (hu.trans hU)) hW hw
    (mul_nonneg (hu.trans hU) (hv.trans hV)))) hlt

private theorem three_lower {u v w U V W : ℚ} (h : u * v * w = 2)
    (hu : U ≤ u) (hv : V ≤ v) (hw : W ≤ w) (hU : 0 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W)
    (hlt : 2 < U * V * W) :
    False :=
  (not_lt_of_ge (h ▸ mul_le_mul (mul_le_mul hu hv hV (hU.trans hu)) hw hW
    (mul_nonneg (hU.trans hu) (hV.trans hv)))) hlt

private theorem minimumRatio {p a : ℕ} (hp : 2 ≤ p) (ha : 2 ≤ a) :
    1 ≤ localRatio p ((p : ℚ) ^ a) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  exact (ratio_one_lt hp' (pow_le_pow_right₀ (by linarith) ha)).le

private theorem ratio_nonneg {p a : ℕ} (hp : 2 ≤ p) (ha : 2 ≤ a) :
    0 ≤ localRatio p ((p : ℚ) ^ a) :=
  zero_le_one.trans (minimumRatio hp ha)

private theorem naturalLimit {p a k : ℕ} (hk : 1 < k) (hp : k ≤ p) :
    localRatio p ((p : ℚ) ^ a) ≤ (k : ℚ) / ((k : ℚ) - 1) := by
  exact ratio_limit (by exact_mod_cast hk) (by exact_mod_cast hp)
    (pow_nonneg (by exact_mod_cast (Nat.zero_le p)) _)

-- The last interval in each exponent contains its entire tail.
private def clipped (a cap : ℕ) : Fin (cap + 1) :=
  ⟨min (a - 2) cap, Nat.lt_succ_of_le (min_le_right _ _)⟩

private def ratioBounds (p : ℚ) (cap : ℕ) (i : Fin (cap + 1)) : ℚ × ℚ :=
  let low := localRatio p (p ^ (i.val + 2))
  (low, if i.val = cap then p / (p - 1) else low)

private theorem clipBounds {p a : ℕ} (hp : 2 ≤ p) (ha : 2 ≤ a) (cap : ℕ) :
    (ratioBounds p cap (clipped a cap)).1 ≤ localRatio p ((p : ℚ) ^ a) ∧
      localRatio p ((p : ℚ) ^ a) ≤ (ratioBounds p cap (clipped a cap)).2 := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast (show 1 < p by omega)
  have hlo : (clipped a cap).val + 2 ≤ a := by
    change min (a - 2) cap + 2 ≤ a
    have := min_le_left (a - 2) cap
    omega
  refine ⟨powerLower hp'.le hlo, ?_⟩
  unfold ratioBounds
  split
  · exact ratio_limit hp' le_rfl (by positivity)
  · rename_i h
    have he : (clipped a cap).val + 2 = a := by
      change min (a - 2) cap ≠ cap at h
      have hl : a - 2 ≤ cap := by
        by_contra! hn
        exact h (min_eq_right hn.le)
      change min (a - 2) cap + 2 = a
      rw [min_eq_left hl]
      omega
    rw [he]

private def thirdBase (j : Fin 3) : ℕ := if j = 0 then 7 else if j = 1 then 11 else 13

private theorem oddBoxCertificate : ∀ (j : Fin 3) (a : Fin 5) (b c : Fin 3),
    let u := ratioBounds 3 4 a
    let v := ratioBounds 5 2 b
    let w := ratioBounds (thirdBase j) 2 c
    u.2 * v.2 * w.2 < 2 ∨ 2 < u.1 * v.1 * w.1 := by decide +kernel

private theorem oddBasesSmall {a b c : ℕ} (j : Fin 3) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (h : localRatio 3 (3 ^ a) * localRatio 5 (5 ^ b) *
      localRatio (thirdBase j) ((thirdBase j : ℚ) ^ c) = 2) : False := by
  have hr : 2 ≤ thirdBase j := by fin_cases j <;> decide
  have hu := clipBounds (p := 3) (by decide) ha 4
  have hv := clipBounds (p := 5) (by decide) hb 2
  have hw := clipBounds hr hc 2
  rcases oddBoxCertificate j (clipped a 4) (clipped b 2) (clipped c 2) with hlt | hgt
  · exact three_upper (ratio_nonneg (p := 3) (by decide) ha)
      (ratio_nonneg (p := 5) (by decide) hb) (ratio_nonneg hr hc) h hu.2 hv.2 hw.2 hlt
  · have hmin (x cap : ℕ) : 2 ≤ (clipped x cap).val + 2 := by omega
    exact three_lower h hu.1 hv.1 hw.1
      (ratio_nonneg (p := 3) (by decide) (hmin a 4))
      (ratio_nonneg (p := 5) (by decide) (hmin b 2))
      (ratio_nonneg hr (hmin c 2)) hgt

private theorem oddBases {p q r a b c : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (h : localRatio p ((p : ℚ) ^ a) * localRatio q ((q : ℚ) ^ b) *
      localRatio r ((r : ℚ) ^ c) = 2) : False := by
  have hu := ratio_nonneg (by omega : 2 ≤ p) ha
  have hv := ratio_nonneg (by omega : 2 ≤ q) hb
  have hw := ratio_nonneg (by omega : 2 ≤ r) hc
  by_cases hp5 : 5 ≤ p
  · exact three_upper hu hv hw h
      (naturalLimit (k := 5) (by decide) hp5)
      (naturalLimit (k := 6) (by decide) (by omega))
      (naturalLimit (k := 7) (by decide) (by omega)) (by norm_num)
  have ep : p = 3 := by interval_cases p <;> norm_num at *
  subst p
  by_cases hq7 : 7 ≤ q
  · have hr9 : 9 ≤ r := by
      by_contra! hsmall
      have he : r = 8 := by omega
      subst r
      norm_num at hr
    exact three_upper hu hv hw h
      (naturalLimit (k := 3) (by decide) (by decide))
      (naturalLimit (k := 7) (by decide) hq7)
      (naturalLimit (k := 9) (by decide) hr9) (by norm_num)
  have eq : q = 5 := by interval_cases q <;> norm_num at *
  subst q
  by_cases hr17 : 17 ≤ r
  · exact three_upper hu hv hw h
      (naturalLimit (k := 3) (by decide) (by decide))
      (naturalLimit (k := 5) (by decide) (by decide))
      (naturalLimit (k := 17) (by decide) hr17) (by norm_num)
  interval_cases r <;> first
    | exact oddBasesSmall 0 ha hb hc h
    | exact oddBasesSmall 1 ha hb hc h
    | exact oddBasesSmall 2 ha hb hc h
    | norm_num at hr

private theorem evenWithThree {r a b c : ℕ} (hr : r.Prime) (hr3 : 3 < r)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (h : localRatio 2 (2 ^ a) * localRatio 3 (3 ^ b) * localRatio r ((r : ℚ) ^ c) = 2) :
    False := by
  by_cases ha3 : 3 ≤ a
  · exact three_lower h
      (powerLower (p := 2) (by norm_num) ha3)
      (powerLower (p := 3) (by norm_num) hb)
      (minimumRatio (by omega) hc)
      (by norm_num [localRatio]) (by norm_num [localRatio]) zero_le_one
      (by norm_num [localRatio])
  obtain rfl : a = 2 := by omega
  by_cases hb3 : 3 ≤ b
  · have hr' : (2 : ℚ) ≤ r := by exact_mod_cast (show 2 ≤ r by omega)
    have hw : 1 < localRatio r ((r : ℚ) ^ c) :=
      ratio_one_lt hr' (pow_le_pow_right₀ (by linarith) hc)
    have huv : 2 ≤ localRatio 2 (2 ^ 2) * localRatio 3 (3 ^ b) := calc
      2 = localRatio 2 (2 ^ 2) * localRatio 3 (3 ^ 3) := by norm_num [localRatio]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (powerLower (p := 3) (by norm_num) hb3) (by norm_num [localRatio])
    have hpos : 0 < localRatio 2 (2 ^ 2) * localRatio 3 (3 ^ b) := by linarith only [huv]
    have hh := mul_lt_mul_of_pos_left hw hpos
    rw [mul_one, h] at hh
    exact (not_lt_of_ge huv) hh
  obtain rfl : b = 2 := by omega
  by_cases hr13 : 13 ≤ r
  · exact three_upper (by norm_num [localRatio]) (by norm_num [localRatio])
      (ratio_nonneg (by omega : 2 ≤ r) hc) h le_rfl le_rfl
      (naturalLimit (k := 13) (by decide) hr13) (by norm_num [localRatio])
  have hsmall : r = 5 ∨ r = 7 ∨ r = 11 := by
    interval_cases r <;> norm_num at *
  rcases hsmall with rfl | rfl | rfl
  · exact three_lower (by simpa using h)
      (le_rfl : localRatio 2 (2 ^ 2) ≤ _) (le_rfl : localRatio 3 (3 ^ 2) ≤ _)
      (powerLower (p := 5) (by norm_num) hc)
      (by norm_num [localRatio]) (by norm_num [localRatio]) (by norm_num [localRatio])
      (by norm_num [localRatio])
  · exact three_lower (by simpa using h)
      (le_rfl : localRatio 2 (2 ^ 2) ≤ _) (le_rfl : localRatio 3 (3 ^ 2) ≤ _)
      (powerLower (p := 7) (by norm_num) hc)
      (by norm_num [localRatio]) (by norm_num [localRatio]) (by norm_num [localRatio])
      (by norm_num [localRatio])
  · by_cases hc3 : 3 ≤ c
    · exact three_lower (by simpa using h)
        (le_rfl : localRatio 2 (2 ^ 2) ≤ _) (le_rfl : localRatio 3 (3 ^ 2) ≤ _)
        (powerLower (p := 11) (by norm_num) hc3)
        (by norm_num [localRatio]) (by norm_num [localRatio]) (by norm_num [localRatio])
        (by norm_num [localRatio])
    obtain rfl : c = 2 := by omega
    norm_num [localRatio] at h

-- After removing p + 1 from the two sums at p^(2k+1), these are their values.
private def oddDenom (p : ℤ) : ℕ → ℤ
  | 0 => 1
  | k + 1 => oddDenom p k + (p - 1) * p ^ (2 * k + 1)

private def oddNumer (p : ℤ) : ℕ → ℤ
  | 0 => 1
  | k + 1 => oddNumer p k + p ^ (2 * (k + 1))

private theorem oddDenom_spec (p : ℤ) (k : ℕ) :
    (p + 1) * oddDenom p k = p ^ (2 * k + 1) + 1 := by
  induction k with
  | zero => simp [oddDenom]
  | succ k ih =>
    rw [oddDenom, show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]
    linear_combination ih

private theorem oddNumer_spec (p : ℤ) (k : ℕ) :
    (p - 1) * oddNumer p k = p * oddDenom p k - 1 := by
  induction k with
  | zero => simp [oddNumer, oddDenom]
  | succ k ih =>
    rw [oddNumer, oddDenom, show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ]
    linear_combination ih

private theorem oddDenom_mono {p : ℤ} (hp : 1 ≤ p) {j k : ℕ} (h : j ≤ k) :
    oddDenom p j ≤ oddDenom p k := by
  have hpow := pow_le_pow_right₀ hp (show 2 * j + 1 ≤ 2 * k + 1 by omega)
  have h' : (p + 1) * oddDenom p j ≤ (p + 1) * oddDenom p k := by
    rw [oddDenom_spec, oddDenom_spec]
    omega
  exact le_of_mul_le_mul_left h' (by omega)

private theorem oddDenom_pos {p : ℤ} (hp : 1 ≤ p) (k : ℕ) : 0 < oddDenom p k := by
  have h := oddDenom_mono hp (Nat.zero_le k)
  change 1 ≤ oddDenom p k at h
  omega

private theorem oddDenom_lower {p : ℤ} (hp : 5 ≤ p) {k : ℕ} (hk : 1 ≤ k) :
    3 * p - 2 ≤ oddDenom p k := by
  have h := oddDenom_mono (by omega : 1 ≤ p) hk
  change 1 + (p - 1) * p ^ 1 ≤ oddDenom p k at h
  nlinarith only [h, mul_nonneg (show 0 ≤ p - 4 by omega) (show 0 ≤ p by omega)]

private theorem oddDenom_last {p : ℤ} (hp : 1 ≤ p) {j k : ℕ} (h : j + 1 ≤ k) :
    (p - 1) * p ^ (2 * j + 1) ≤ oddDenom p k := by
  apply le_trans _ (oddDenom_mono hp h)
  rw [oddDenom]
  have := oddDenom_pos hp j
  omega

private theorem oddDenom_odd {p : ℤ} (hp : Odd p) (k : ℕ) : Odd (oddDenom p k) := by
  obtain ⟨t, ht⟩ := hp
  have he : Even (p - 1) := ⟨t, by omega⟩
  induction k with
  | zero => simp [oddDenom]
  | succ k ih =>
    rw [oddDenom]
    exact ih.add_even (he.mul_right _)

private theorem oddNumer_gt {p : ℤ} (hp : 5 ≤ p) {k : ℕ} (hk : 1 ≤ k) :
    oddDenom p k < oddNumer p k := by
  have hd := oddDenom_lower hp hk
  have h : (p - 1) * oddDenom p k < (p - 1) * oddNumer p k := by
    nlinarith only [oddNumer_spec p k, hd, hp]
  exact lt_of_mul_lt_mul_left h (by omega)

private theorem castSigmaGeom {p a : ℕ} (hp : p.Prime) :
    ((p : ℤ) - 1) * (σ 1 (p ^ a) : ℤ) = (p : ℤ) ^ (a + 1) - 1 := by
  have h := sigma_geom (a := a) hp
  zify at h
  rw [pow_succ]
  linear_combination h

private theorem oddSigma {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (σ 1 (p ^ (2 * k + 1)) : ℤ) = ((p : ℤ) + 1) * oddNumer p k := by
  have hp' : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  apply mul_left_cancel₀ (show (p : ℤ) - 1 ≠ 0 by omega)
  rw [castSigmaGeom hp, pow_succ]
  linear_combination -(p + 1 : ℤ) * oddNumer_spec p k - p * oddDenom_spec p k

private theorem evenSigma_odd {p : ℕ} (hp : p.Prime) (hpo : Odd p) (k : ℕ) :
    Odd (σ 1 (p ^ (2 * k))) := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
    exact ih.add_even (hpo.pow.add_odd hpo.pow)

private theorem intOdd {n : ℕ} (hn : Odd n) : Odd (n : ℤ) := by
  obtain ⟨k, hk⟩ := hn
  exact ⟨k, by exact_mod_cast hk⟩

private theorem normalizedEquation {q r a b c : ℕ} {d e B C S T : ℤ}
    (hd : 0 < d) (he : 0 < e)
    (hB : (q : ℤ) ^ b + 1 = d * B) (hC : (r : ℤ) ^ c + 1 = e * C)
    (hS : (σ 1 (q ^ b) : ℤ) = d * S) (hT : (σ 1 (r ^ c) : ℤ) = e * T)
    (h : σ 1 (2 ^ a) * σ 1 (q ^ b) * σ 1 (r ^ c) =
      2 * ((2 ^ a + 1) * (q ^ b + 1) * (r ^ c + 1))) :
    (σ 1 (2 ^ a) : ℤ) * S * T = ((σ 1 (2 ^ a) : ℤ) + 3) * B * C := by
  have hm := castSigmaGeom (a := a) Nat.prime_two
  norm_num [pow_succ] at hm
  zify at h
  rw [hB, hC, hS, hT] at h
  apply mul_left_cancel₀ (mul_pos hd he).ne'
  linear_combination h - (d * e * B * C) * hm

private theorem twoSigma {a : ℕ} :
    (σ 1 (2 ^ a) : ℤ) + 1 = 2 ^ (a + 1) := by
  have h := castSigmaGeom (a := a) Nat.prime_two
  norm_num at h ⊢
  linarith only [h]

private theorem castOdd {p : ℤ} (hp : Odd p) :
    (p : ZMod 4) = 1 ∨ (p : ZMod 4) = 3 := by
  obtain ⟨k, rfl⟩ := hp
  push_cast
  exact (by decide : ∀ x : ZMod 4, 2 * x + 1 = 1 ∨ 2 * x + 1 = 3) _

private theorem oddNumer_mod4 {p : ℤ} (hp : Odd p) (k : ℕ) :
    (oddNumer p k : ZMod 4) = (k : ZMod 4) + 1 := by
  have hp2 : (p : ZMod 4) ^ 2 = 1 := by
    rcases castOdd hp with h | h <;> rw [h] <;> decide
  induction k with
  | zero => simp [oddNumer]
  | succ k ih =>
    rw [oddNumer]
    push_cast
    rw [ih, pow_mul, hp2, one_pow]

private theorem mPlusThreeMod4 {a : ℕ} {m : ℤ} (ha : 2 ≤ a) (hm : m + 1 = 2 ^ (a + 1)) :
    ((m : ZMod 4) + 3) = 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 2 := ⟨a - 2, by omega⟩
  have h := congrArg (fun x : ℤ => (x : ZMod 4)) hm
  push_cast at h
  rw [show k + 2 + 1 = k + 3 by omega, pow_add,
    show (2 : ZMod 4) ^ 3 = 0 by decide, mul_zero] at h
  calc
    (m : ZMod 4) + 3 = ((m : ZMod 4) + 1) + 2 := by ring
    _ = 2 := by rw [h, zero_add]

private theorem oddBothSmall {a : ℕ} {q r m : ℤ} (ha : 2 ≤ a)
    (hm : m + 1 = 2 ^ (a + 1)) (hq : Odd q) (hr : Odd r)
    (h : m * oddNumer q 1 * oddNumer r 1 =
      (m + 3) * oddDenom q 1 * oddDenom r 1) : False := by
  have e := congrArg (fun x : ℤ => (x : ZMod 4)) h
  push_cast at e
  rw [oddNumer_mod4 hq, oddNumer_mod4 hr, mPlusThreeMod4 ha hm] at e
  change (m : ZMod 4) * 2 * 2 = 2 * (oddDenom q 1 : ZMod 4) * (oddDenom r 1 : ZMod 4) at e
  rw [mul_assoc (m : ZMod 4), show (2 : ZMod 4) * 2 = 0 by decide, mul_zero] at e
  rcases castOdd (oddDenom_odd hq 1) with hq' | hq' <;>
    rcases castOdd (oddDenom_odd hr 1) with hr' | hr' <;>
    rw [hq', hr'] at e <;> exact (by decide : ¬ _) e

private theorem oddMixedSmall {a l : ℕ} {r m B S : ℤ} (ha : 2 ≤ a) (hl : 1 ≤ l)
    (hm : m + 1 = 2 ^ (a + 1)) (hr : Odd r) (hB : Even B) (hS : Odd S)
    (h : m * S * oddNumer r l = (m + 3) * B * oddDenom r l) : 3 ≤ l := by
  by_contra! hlt
  have e := congrArg (fun x : ℤ => (x : ZMod 4)) h
  push_cast at e
  rw [mPlusThreeMod4 ha hm, oddNumer_mod4 hr] at e
  have hBe : (2 : ZMod 4) * (B : ZMod 4) = 0 := by
    obtain ⟨t, ht⟩ := hB
    rw [ht]
    push_cast
    rw [show (2 : ZMod 4) * ((t : ZMod 4) + (t : ZMod 4)) = 4 * (t : ZMod 4) by ring,
      show (4 : ZMod 4) = 0 by decide, zero_mul]
  rw [hBe, zero_mul] at e
  have hmo : Odd m := by
    rw [pow_succ] at hm
    exact ⟨2 ^ a - 1, by omega⟩
  interval_cases l <;> rcases castOdd hmo with hm' | hm' <;> rcases castOdd hS with hs' | hs' <;>
    rw [hm', hs'] at e <;> exact (by decide : ¬ _) e

-- Positivity and integrality of X and Y bound the denominator C.
-- The product argument is adapted from the mixed-parity proof of the child reduction.
private theorem boundedOddExponent {a : ℕ} {q r m B C S T u : ℤ}
    (hq : 5 ≤ q) (hr : 5 ≤ r) (hrOdd : Odd r) (ha : 2 ≤ a)
    (hm : m + 1 = 2 ^ (a + 1)) (hB : 0 < B) (hS : B < S) (hC : 3 * r - 2 ≤ C)
    (hSB : (q - 1) * S = q * B - u) (hTC : (r - 1) * T = r * C - 1)
    (he : m * S * T = (m + 3) * B * C)
    (hbig : (u = 1 ∧ (r - 1) * r ^ 3 ≤ C) ∨
      (u = q + 1 ∧ (r - 1) * r ^ 5 ≤ C)) : False := by
  have hmp : 7 ≤ m := by
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) (show 3 ≤ a + 1 by omega)
    norm_num at h
    omega
  have hCp : 0 < C := by omega
  have hSp : 0 < S := by omega
  have hTp : 0 < T := by
    have h : 0 < (r - 1) * T := by
      rw [hTC]
      have hh := mul_pos (show 0 < r - 1 by omega) hCp
      nlinarith only [hh, hCp]
    exact pos_of_mul_pos_right h (by omega)
  have hratio : m * T < (m + 3) * C := by
    apply lt_of_mul_lt_mul_right _ hB.le
    have h := mul_lt_mul_of_pos_left hS (mul_pos (show 0 < m by omega) hTp)
    linarith only [h, he]
  have hratio' : m * (C - 1) < 3 * (r - 1) * C := by
    have h := mul_lt_mul_of_pos_left hratio (show 0 < r - 1 by omega)
    linarith only [h, congrArg (m * ·) hTC]
  have hm3 : m ≤ 3 * r - 3 := by
    by_contra! h
    have h' := mul_le_mul_of_nonneg_right (show 3 * r - 2 ≤ m by omega)
      (show 0 ≤ C - 1 by omega)
    linarith only [hratio', h', hC]
  have hmodTwo : m % 2 = 1 := by
    rw [pow_succ] at hm
    omega
  have hmodThree : m ≠ 3 * r - 4 := by
    intro h
    have hd : (3 : ℤ) ∣ (2 : ℤ) ^ (a + 1) := ⟨r - 1, by omega⟩
    have hd' : 3 ∣ (2 : ℕ) ^ (a + 1) := by exact_mod_cast hd
    exact (by decide : ¬ 3 ∣ (2 : ℕ)) (Nat.prime_three.dvd_of_dvd_pow hd')
  have hmBound : m ≤ 3 * r - 6 := by
    obtain ⟨k, hk⟩ := hrOdd
    omega
  let D := m * q * r - (m + 3) * (q - 1) * (r - 1)
  let X := m * r * S - (m + 3) * (r - 1) * B
  let Y := m * q * T - (m + 3) * (q - 1) * C
  have hX : C * X = m * S := by
    dsimp [X]
    linear_combination -(m * S) * hTC + (r - 1) * he
  have hY : B * Y = m * u * T := by
    dsimp [Y]
    linear_combination -(m * T) * hSB + (q - 1) * he
  have hup : 0 < u := by rcases hbig with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have hXp : 0 < X := by
    have h : 0 < C * X := hX ▸ mul_pos (show 0 < m by omega) hSp
    exact pos_of_mul_pos_right h hCp.le
  have hYp : 0 < Y := by
    have h : 0 < B * Y := hY ▸ mul_pos (mul_pos (show 0 < m by omega) hup) hTp
    exact pos_of_mul_pos_right h hB.le
  have hXY : X * Y = m * (m + 3) * u := by
    apply mul_left_cancel₀ (mul_pos hB hCp).ne'
    calc
      B * C * (X * Y) = (C * X) * (B * Y) := by ring
      _ = m * S * (m * u * T) := by rw [hX, hY]
      _ = B * C * (m * (m + 3) * u) := by linear_combination (m * u) * he
  have hYbd : Y ≤ m * (m + 3) * u := by
    rw [← hXY]
    simpa using mul_le_mul_of_nonneg_right (show 1 ≤ X by omega) hYp.le
  have hD : D * C = (r - 1) * Y + m * q := by
    dsimp [D, Y]
    linear_combination -(m * q) * hTC
  have hDp : 0 < D := by
    have h : 0 < D * C := by
      rw [hD]
      exact add_pos (mul_pos (by omega) hYp) (mul_pos (by omega) (by omega))
    exact pos_of_mul_pos_left h hCp.le
  have hDb : D * C ≤ m * (m + 3) * u * (r - 1) + m * q := by
    rw [hD]
    have h := mul_le_mul_of_nonneg_left hYbd (show 0 ≤ r - 1 by omega)
    linarith only [h]
  have hqbd : q ≤ r * (r - 2) := by
    have h := mul_le_mul_of_nonneg_right hmBound (show 0 ≤ q - 1 by omega)
    have h' := mul_le_mul_of_nonneg_right hmBound (show 0 ≤ r by omega)
    have hD' : D = m * r - (3 * r - 3 - m) * (q - 1) := by dsimp [D]; ring
    rw [hD'] at hDp
    linarith only [hDp, h, h']
  have hmq : m * q < 3 * r ^ 3 := by
    have h := mul_le_mul (show m ≤ 3 * r by omega) hqbd
      (show 0 ≤ q by omega) (show 0 ≤ 3 * r by omega)
    linarith only [h, sq_pos_of_pos (show 0 < r by omega)]
  have hmProd : m * (m + 3) ≤ 9 * r ^ 2 := by
    have h := mul_le_mul (show m ≤ 3 * r by omega) (show m + 3 ≤ 3 * r by omega)
      (show 0 ≤ m + 3 by omega) (show 0 ≤ 3 * r by omega)
    linarith only [h]
  have hCD : C ≤ D * C := by
    simpa using mul_le_mul_of_nonneg_right (show 1 ≤ D by omega) hCp.le
  by_cases hlarge : 13 ≤ r
  · rcases hbig with ⟨rfl, hlow⟩ | ⟨rfl, hlow⟩
    · have h₁ : 12 * r ^ 3 ≤ (r - 1) * r ^ 3 :=
        mul_le_mul_of_nonneg_right (show 12 ≤ r - 1 by omega) (by positivity)
      have h₂ := mul_le_mul hmProd (show r - 1 ≤ r by omega)
        (show 0 ≤ r - 1 by omega) (show 0 ≤ 9 * r ^ 2 by positivity)
      linarith only [h₁.trans (hlow.trans hCD), h₂, hDb, hmq]
    · have h₁ : 12 * r ^ 5 ≤ (r - 1) * r ^ 5 :=
        mul_le_mul_of_nonneg_right (show 12 ≤ r - 1 by omega) (by positivity)
      have hq2 : q + 1 ≤ r ^ 2 := by linarith only [hqbd, hr]
      have h₂ := mul_le_mul (mul_le_mul hmProd hq2 (show 0 ≤ q + 1 by omega)
        (show 0 ≤ 9 * r ^ 2 by positivity)) (show r - 1 ≤ r by omega)
        (show 0 ≤ r - 1 by omega) (show 0 ≤ 9 * r ^ 2 * r ^ 2 by positivity)
      have h₃ := pow_le_pow_right₀ (show 1 ≤ r by omega) (by decide : 3 ≤ 5)
      linarith only [h₁.trans (hlow.trans hCD), h₂, h₃, hDb, hmq]
  · have hamax : a ≤ 3 := by
      by_contra! h
      have h' := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) (show 5 ≤ a + 1 by omega)
      norm_num at h'
      omega
    have hmValues : m = 7 ∨ m = 15 := by
      interval_cases a <;> norm_num at hm <;> omega
    rcases hbig with ⟨rfl, hlow⟩ | ⟨rfl, hlow⟩
    all_goals
      have hF := (mul_le_mul_of_nonneg_left hlow hDp.le).trans hDb
      dsimp [D] at hDp hF
      rcases hmValues with rfl | rfl <;> interval_cases r <;>
        ring_nf at hDp hF hmBound <;> omega

private theorem bothOddLarge {a q r k l : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hq5 : 5 ≤ q) (hr5 : 5 ≤ r) (ha : 2 ≤ a) (hk : 1 ≤ k) (hl : 2 ≤ l)
    (h : σ 1 (2 ^ a) * σ 1 (q ^ (2 * k + 1)) * σ 1 (r ^ (2 * l + 1)) =
      2 * ((2 ^ a + 1) * (q ^ (2 * k + 1) + 1) * (r ^ (2 * l + 1) + 1))) : False := by
  have hqi : (5 : ℤ) ≤ q := by exact_mod_cast hq5
  have hri : (5 : ℤ) ≤ r := by exact_mod_cast hr5
  have hro := intOdd (hr.odd_of_ne_two (by omega))
  have h' := normalizedEquation (by omega) (by omega) (oddDenom_spec q k).symm
    (oddDenom_spec r l).symm (oddSigma hq k) (oddSigma hr l) h
  exact boundedOddExponent hqi hri hro ha twoSigma (oddDenom_pos (by omega) k)
    (oddNumer_gt hqi hk) (oddDenom_lower hri (by omega)) (oddNumer_spec q k) (oddNumer_spec r l)
    h' (Or.inl ⟨rfl, oddDenom_last (j := 1) (by omega) hl⟩)

private theorem bothOdd {a b c q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hq5 : 5 ≤ q) (hr5 : 5 ≤ r) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hbo : Odd b) (hco : Odd c)
    (h : σ 1 (2 ^ a) * σ 1 (q ^ b) * σ 1 (r ^ c) =
      2 * ((2 ^ a + 1) * (q ^ b + 1) * (r ^ c + 1))) : False := by
  obtain ⟨k, rfl⟩ := hbo
  obtain ⟨l, rfl⟩ := hco
  by_cases hl : 2 ≤ l
  · exact bothOddLarge hq hr hq5 hr5 ha (by omega) hl h
  by_cases hk : 2 ≤ k
  · exact bothOddLarge (k := l) hr hq hr5 hq5 ha (by omega) hk (by linear_combination h)
  obtain rfl : k = 1 := by omega
  obtain rfl : l = 1 := by omega
  have h' := normalizedEquation (by omega) (by omega) (oddDenom_spec q 1).symm
    (oddDenom_spec r 1).symm (oddSigma hq 1) (oddSigma hr 1) h
  exact oddBothSmall ha twoSigma (intOdd (hq.odd_of_ne_two (by omega)))
    (intOdd (hr.odd_of_ne_two (by omega))) h'

private theorem mixedOdd {a b c q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hq5 : 5 ≤ q) (hr5 : 5 ≤ r) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hbe : Even b) (hco : Odd c)
    (h : σ 1 (2 ^ a) * σ 1 (q ^ b) * σ 1 (r ^ c) =
      2 * ((2 ^ a + 1) * (q ^ b + 1) * (r ^ c + 1))) : False := by
  obtain ⟨k, rfl⟩ := even_iff_two_dvd.1 hbe
  obtain ⟨l, rfl⟩ := hco
  have hqi : (5 : ℤ) ≤ q := by exact_mod_cast hq5
  have hri : (5 : ℤ) ≤ r := by exact_mod_cast hr5
  have hqo := hq.odd_of_ne_two (by omega)
  have hro := intOdd (hr.odd_of_ne_two (by omega))
  let B := (q : ℤ) ^ (2 * k) + 1
  let S := (σ 1 (q ^ (2 * k)) : ℤ)
  have hB : 0 < B := by dsimp [B]; positivity
  have hEven : Even B := (intOdd hqo).pow.add_odd odd_one
  have hOdd : Odd S := intOdd (evenSigma_odd hq hqo k)
  have h' := normalizedEquation (d := 1) (by norm_num) (by omega)
    (show (q : ℤ) ^ (2 * k) + 1 = 1 * B by simp [B])
    (oddDenom_spec r l).symm (show (σ 1 (q ^ (2 * k)) : ℤ) = 1 * S by simp [S])
    (oddSigma hr l) h
  have hl := oddMixedSmall ha (by omega) twoSigma hro hEven hOdd h'
  have hSB : ((q : ℤ) - 1) * S = (q : ℤ) * B - ((q : ℤ) + 1) := by
    have hGeom := castSigmaGeom (a := 2 * k) hq
    rw [pow_succ] at hGeom
    dsimp [B, S]
    linear_combination hGeom
  have hS : B < S := by
    have hPow : (q : ℤ) ^ 2 ≤ (q : ℤ) ^ (2 * k) :=
      pow_le_pow_right₀ (by omega) (by omega)
    have hh : ((q : ℤ) - 1) * B < ((q : ℤ) - 1) * S := by
      rw [hSB]
      dsimp [B]
      have h0 := mul_pos (show 0 < (q : ℤ) - 2 by omega) (show 0 < (q : ℤ) by omega)
      linarith only [hPow, h0]
    exact lt_of_mul_lt_mul_left hh (by omega)
  exact boundedOddExponent hqi hri hro ha twoSigma hB hS (oddDenom_lower hri (by omega))
    hSB (oddNumer_spec r l) h' (Or.inr ⟨rfl, oddDenom_last (j := 2) (by omega) hl⟩)

private theorem evenBase {a b c q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hq5 : 5 ≤ q) (hr5 : 5 ≤ r) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (h : σ 1 (2 ^ a) * σ 1 (q ^ b) * σ 1 (r ^ c) =
      2 * ((2 ^ a + 1) * (q ^ b + 1) * (r ^ c + 1))) : False := by
  rcases Nat.even_or_odd b with he | ho
  · rcases Nat.even_or_odd c with he' | ho'
    · obtain ⟨k, rfl⟩ := even_iff_two_dvd.1 he
      obtain ⟨l, rfl⟩ := even_iff_two_dvd.1 he'
      have e := sigma_geom (a := a) Nat.prime_two
      have hs : Odd (σ 1 (2 ^ a)) := Nat.odd_iff.2 (by omega)
      have hq' := evenSigma_odd hq (hq.odd_of_ne_two (by omega)) k
      have hr' := evenSigma_odd hr (hr.odd_of_ne_two (by omega)) l
      have hodd := (hs.mul hq').mul hr'
      rw [h] at hodd
      exact Nat.not_odd_iff_even.2 (even_two_mul _) hodd
    · exact mixedOdd hq hr hq5 hr5 ha hb hc he ho' h
  · rcases Nat.even_or_odd c with he' | ho'
    · exact mixedOdd hr hq hr5 hq5 ha hc hb he' ho (by linear_combination h)
    · exact bothOdd hq hr hq5 hr5 ha hb hc ho ho' h

-- The coprime quotient formulation implements the unitary split from PR 1353.
private theorem unitaryMem {n d : ℕ} (hn : 0 < n) :
    d ∈ unitaryDivisors n ↔ ∃ e, n = d * e ∧ d.Coprime e := by
  simp only [unitaryDivisors, Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨⟨e, h⟩, _⟩, hc⟩
    have hd : 0 < d := Nat.pos_of_mul_pos_right (h ▸ hn)
    rw [h, Nat.mul_div_cancel_left _ hd] at hc
    exact ⟨e, h, hc⟩
  · rintro ⟨e, h, hc⟩
    have hd : 0 < d := Nat.pos_of_mul_pos_right (h ▸ hn)
    refine ⟨⟨⟨e, h⟩, hn.ne'⟩, ?_⟩
    simpa [h, Nat.mul_div_cancel_left _ hd] using hc

private theorem unitarySplit {m q : ℕ} (hm : 0 < m) (hq : IsPrimePow q) (hqM : q.Coprime m) :
    unitaryDivisors (m * q) = unitaryDivisors m ∪ (unitaryDivisors m).image (· * q) := by
  ext d
  rw [Finset.mem_union, Finset.mem_image, unitaryMem (Nat.mul_pos hm hq.pos), unitaryMem hm]
  constructor
  · rintro ⟨e, he, hde⟩
    have hdiv : q ∣ d * e := he ▸ dvd_mul_left q m
    rcases (hde.isPrimePow_dvd_mul hq).1 hdiv with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · have hM : m = b * e := Nat.eq_of_mul_eq_mul_right hq.pos (by linear_combination he)
      exact Or.inr ⟨b, (unitaryMem hm).2 ⟨e, hM, (Nat.coprime_mul_iff_left.1 hde).2⟩,
        mul_comm _ _⟩
    · have hM : m = d * b := Nat.eq_of_mul_eq_mul_right hq.pos (by linear_combination he)
      exact Or.inl ⟨b, hM, (Nat.coprime_mul_iff_right.1 hde).2⟩
  · rintro (⟨e, he, hde⟩ | ⟨b, hb, rfl⟩)
    · have hqd : q.Coprime d := (Nat.coprime_mul_iff_right.1 (he ▸ hqM)).1
      exact ⟨e * q, by rw [he, mul_assoc], hde.mul_right hqd.symm⟩
    · obtain ⟨e, he, hbe⟩ := (unitaryMem hm).1 hb
      have hqe : q.Coprime e := (Nat.coprime_mul_iff_right.1 (he ▸ hqM)).2
      exact ⟨e, by rw [he]; ring, hbe.mul_left hqe⟩

private theorem unitarySum {m q : ℕ} (hm : 0 < m) (hq : IsPrimePow q) (hqM : q.Coprime m) :
    usigma (m * q) = usigma m * (q + 1) := by
  have hdis : Disjoint (unitaryDivisors m) ((unitaryDivisors m).image (· * q)) := by
    rw [Finset.disjoint_left]
    intro d hd hmem
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hmem
    obtain ⟨e, he, _⟩ := (unitaryMem hm).1 hd
    have hdvd : q ∣ m := ⟨b * e, by rw [he]; ring⟩
    exact hq.ne_one (hqM.eq_one_of_dvd hdvd)
  unfold usigma
  rw [unitarySplit hm hq hqM, Finset.sum_union hdis,
    Finset.sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right hq.pos h),
    ← Finset.sum_mul, mul_add, mul_one, add_comm]

private theorem tripleEquation {p q r a b c : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : A (p ^ a * q ^ b * r ^ c)) :
    σ 1 (p ^ a) * σ 1 (q ^ b) * σ 1 (r ^ c) =
      2 * ((p ^ a + 1) * (q ^ b + 1) * (r ^ c + 1)) := by
  have cpq := ((Nat.coprime_primes hp hq).2 hpq).pow a b
  have cpr := ((Nat.coprime_primes hp hr).2 hpr).pow a c
  have cqr := ((Nat.coprime_primes hq hr).2 hqr).pow b c
  have cpqr := cpr.mul_left cqr
  have primePow {s j : ℕ} (hs : s.Prime) (hj : 0 < j) : IsPrimePow (s ^ j) :=
    (isPrimePow_nat_iff _).2 ⟨s, j, hs, hj, rfl⟩
  have hOne : usigma 1 = 1 := by decide
  have hP : usigma (p ^ a) = p ^ a + 1 := by
    simpa only [one_mul, hOne] using
      (unitarySum (m := 1) Nat.zero_lt_one (primePow hp ha) (Nat.coprime_one_right _))
  have e := h.2
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime cpqr,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime cpq,
    unitarySum (mul_pos (pow_pos hp.pos a) (pow_pos hq.pos b)) (primePow hr hc) cpqr.symm,
    unitarySum (pow_pos hp.pos a) (primePow hq hb) cpq.symm, hP] at e
  exact e

private theorem ordered {p q r a b c : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) :
    ¬ A (p ^ a * q ^ b * r ^ c) := by
  intro hA
  have h := tripleEquation hp hq hr hpq.ne (hpq.trans hqr).ne hqr.ne
    (by omega) (by omega) (by omega) hA
  by_cases hp2 : p = 2
  · subst p
    by_cases hq3 : q = 3
    · subst q
      exact evenWithThree hr hqr ha hb hc (ratioEquation Nat.prime_two Nat.prime_three hr h)
    have hq5 : 5 ≤ q := by
      by_contra! hsmall
      have e : q = 4 := by omega
      subst q
      norm_num at hq
    exact evenBase hq hr hq5 (by omega) ha hb hc h
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  exact oddBases hp hq hr hp3 hpq hqr ha hb hc (ratioEquation hp hq hr h)

private theorem unordered {p q r a b c : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) :
    ¬ A (p ^ a * q ^ b * r ^ c) := by
  rcases lt_or_gt_of_ne hpq with pq | qp <;> rcases lt_or_gt_of_ne hpr with pr | rp <;>
    rcases lt_or_gt_of_ne hqr with qr | rq
  · exact ordered hp hq hr pq qr ha hb hc
  · simpa only [mul_right_comm] using ordered hp hr hq pr rq ha hc hb
  · omega
  · simpa only [mul_assoc, mul_comm, mul_left_comm] using ordered hr hp hq rp pq hc ha hb
  · simpa only [mul_assoc, mul_comm, mul_left_comm] using ordered hq hp hr qp pr hb ha hc
  · omega
  · simpa only [mul_assoc, mul_comm, mul_left_comm] using ordered hq hr hp qr rp hb hc ha
  · simpa only [mul_assoc, mul_comm, mul_left_comm] using ordered hr hq hp rq qp hc hb ha

theorem noPrimitive (n : ℕ) (hcard : n.primeFactors.card = 3) : ¬ IsPrimitiveTerm n := by
  intro hprim
  have hn : A n := hprim.mem
  have hn0 := hn.1.ne'
  have exponent {p : ℕ} (hmem : p ∈ n.primeFactors) : 2 ≤ n.factorization p :=
    ((Nat.prime_of_mem_primeFactors hmem).pow_dvd_iff_le_factorization hn0).1
      (powerful_of_isPrimitiveTerm hprim p hmem)
  obtain ⟨p, q, r, hpq, hpr, hqr, hset⟩ := Finset.card_eq_three.1 hcard
  have pm : p ∈ n.primeFactors := by simp [hset]
  have qm : q ∈ n.primeFactors := by simp [hset]
  have rm : r ∈ n.primeFactors := by simp [hset]
  have fac := Nat.prod_primeFactors_pow_factorization hn0
  rw [hset, Finset.prod_insert (by simp [hpq, hpr]), Finset.prod_pair hqr, ← mul_assoc] at fac
  rw [fac] at hn
  exact unordered (Nat.prime_of_mem_primeFactors pm) (Nat.prime_of_mem_primeFactors qm)
    (Nat.prime_of_mem_primeFactors rm) hpq hpr hqr (exponent pm) (exponent qm) (exponent rm) hn

end A063880Three

theorem OMA.solution : OMA.R_OeisA63880_unique_primitive_108_R1.H1 := by
  exact A063880Three.noPrimitive
