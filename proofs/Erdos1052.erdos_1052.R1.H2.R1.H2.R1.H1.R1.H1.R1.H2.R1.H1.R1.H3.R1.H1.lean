import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
import Mathlib

/-!
Direct step proof of Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3
using mod-105 Cunningham fiber weights.
-/

namespace Erdos1052H1R1H3Proof

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C16
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.Erdos1052C17
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.Erdos1052C19

-- Section 1. Parent bounds for 524287 and 1048573

theorem T524287_no104 {p : ℕ} (hp : p.Prime) (hd : 524287 ∣ p + 1)
    (hsq : ¬ 524287 * 524287 ∣ p + 1)
    (hgap : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → r = 524287 ∨ 13215 ≤ r)
    (h104 : p ≠ 1048573) :
    16777183 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hd
  obtain ⟨e, m, hmo, hj⟩ := split_odd hp hp2 (by norm_num) hd
  have he0 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  by_cases hm1 : m = 1
  · subst hm1; rw [mul_one] at hj
    have hlt2 : 2 ^ e < 2 ^ 4 := by generalize 2 ^ e = t at hj; norm_num; omega
    have he : e < 4 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt2
    obtain rfl : p = 2 * 524287 * 2 ^ e - 1 := by omega
    clear hj hd hsq hgap hlt hp2 hmo he0 hlt2
    interval_cases e
    · exact h104 (by decide)
    · exact absurd hp (not_prime_of_mul (a := 3) (b := 699049) (by decide) (by decide) (by decide))
    · exact absurd hp (not_prime_of_mul (a := 5) (b := 838859) (by decide) (by decide) (by decide))
    · exact absurd hp (not_prime_of_mul (a := 3) (b := 2796197) (by decide) (by decide) (by decide))
  · obtain ⟨r, k, hr, hr2, rfl, hk⟩ := odd_prime_factor hmo hm1
    have hrp : r ∣ p + 1 := ⟨2 * 524287 * 2 ^ e * k, by rw [hj]; ring⟩
    have hrk : r ≤ 2 ^ e * (r * k) :=
      le_trans (Nat.le_mul_of_pos_right r hk) (Nat.le_mul_of_pos_left _ he0)
    rcases hgap r hr hr2 hrp with rfl | h
    · exact hsq ⟨2 * 2 ^ e * k, by rw [hj]; ring⟩
    · generalize 2 ^ e * (r * k) = t at hj hrk; omega

theorem T1048573_13215 {p : ℕ} (hp : p.Prime) (hd : 1048573 ∣ p + 1)
    (hsq : ¬ 1048573 * 1048573 ∣ p + 1)
    (hgap : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → r = 1048573 ∨ 13215 ≤ r) :
    2147477503 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hd
  obtain ⟨e, m, hmo, hj⟩ := split_odd hp hp2 (by norm_num) hd
  have he0 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  by_cases hm1 : m = 1
  · subst hm1; rw [mul_one] at hj
    have hlt2 : 2 ^ e < 2 ^ 10 := by generalize 2 ^ e = t at hj; norm_num; omega
    have he : e < 10 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt2
    obtain rfl : p = 2 * 1048573 * 2 ^ e - 1 := by omega
    clear hj hd hsq hgap hlt hp2 hmo he0 hlt2
    interval_cases e
    · exact absurd hp (not_prime_of_mul (a := 5) (b := 419429) (by decide) (by decide) (by decide))
    · exact absurd hp (not_prime_of_mul (a := 3) (b := 1398097) (by decide) (by decide) (by decide))
    · exact absurd hp (not_prime_of_mul (a := 7) (b := 1198369) (by decide) (by decide) (by decide))
    · exact absurd hp (not_prime_of_mul (a := 3) (b := 5592389) (by decide) (by decide) (by decide))
    · exact absurd hp (not_prime_of_mul (a := 5) (b := 6710867) (by decide) (by decide) (by decide))
    · exact absurd hp (not_prime_of_mul (a := 3) (b := 22369557) (by decide) (by decide) (by decide))
    · exact absurd hp (not_prime_of_mul (a := 13) (b := 10324411) (by decide) (by decide) (by decide))
    · exact absurd hp (not_prime_of_mul (a := 3) (b := 89478229) (by decide) (by decide) (by decide))
    · exact absurd hp (not_prime_of_mul (a := 5) (b := 107373875) (by decide) (by decide) (by decide))
    · exact absurd hp (not_prime_of_mul (a := 3) (b := 357912917) (by decide) (by decide) (by decide))
  · obtain ⟨r, k, hr, hr2, rfl, hk⟩ := odd_prime_factor hmo hm1
    have hrp : r ∣ p + 1 := ⟨2 * 1048573 * 2 ^ e * k, by rw [hj]; ring⟩
    have hrk : r ≤ 2 ^ e * (r * k) :=
      le_trans (Nat.le_mul_of_pos_right r hk) (Nat.le_mul_of_pos_left _ he0)
    rcases hgap r hr hr2 hrp with rfl | h
    · exact hsq ⟨2 * 2 ^ e * k, by rw [hj]; ring⟩
    · generalize 2 ^ e * (r * k) = t at hj hrk; omega

-- Section 2. Mod-105 Cunningham weights and finite kernel-checked tables

def validMod105 (n : ℕ) : Bool :=
  let m := n % 105
  (m % 3 != 0) && (m % 5 != 0) && (m % 7 != 0) &&
    ((m + 1) % 3 != 0) && ((m + 1) % 5 != 0) && ((m + 1) % 7 != 0)

def alphaNum (r : ℕ) : ℕ :=
  let m := r % 105
  if m = 22 then 1056 else
  if m = 37 then 1184 else
  if m = 43 then 64 else
  if m = 46 then 416 else
  if m = 52 then 1184 else
  if m = 58 then 264 else
  if m = 67 then 66 else
  if m = 73 then 289 else
  if m = 82 then 1156 else
  if m = 88 then 296 else
  if m = 103 then 296 else
  2048

def alpha105 (n : ℕ) : ℚ := (alphaNum (n % 105) : ℚ) / 2048

def gammaNum (r k : ℕ) : ℕ :=
  let rk := ((2 ^ k) * r + 104) % 105
  if validMod105 rk then
    let delta := 2048 + alphaNum rk
    let denom := 25000 * 2048 * (2 ^ k) - delta
    (1000000 * 25000 * delta + denom - 1) / denom
  else 0

def combNat (a b : ℕ) : ℕ :=
  a + b + (a * b + 24999999999) / 25000000000

def totalGammaNum (r : ℕ) : ℕ :=
  let g1 := combNat 0 (gammaNum r 1)
  let g2 := combNat g1 (gammaNum r 2)
  let g3 := combNat g2 (gammaNum r 3)
  let g4 := combNat g3 (gammaNum r 4)
  let g5 := combNat g4 (gammaNum r 5)
  let g6 := combNat g5 (gammaNum r 6)
  combNat g6 20834

theorem alphaNum_bounds : ∀ r : Fin 105, 64 ≤ alphaNum r.1 ∧ alphaNum r.1 ≤ 2048 := by
  decide +kernel

theorem step105_table : ∀ (r : Fin 105) (e : Fin 5),
    validMod105 ((2 * 2 ^ e.1 * r.1 + 104) % 105) = true →
    2048 + alphaNum ((2 * 2 ^ e.1 * r.1 + 104) % 105) ≤ 2 * 2 ^ e.1 * alphaNum r.1 := by
  decide +kernel

theorem gammaNum_table : ∀ (r : Fin 105) (k : Fin 6),
    validMod105 ((2 ^ (k.1 + 1) * r.1 + 104) % 105) = true →
    1000000 * 25000 * (2048 + alphaNum ((2 ^ (k.1 + 1) * r.1 + 104) % 105)) ≤
      gammaNum r.1 (k.1 + 1) *
        (25000 * 2048 * 2 ^ (k.1 + 1) - (2048 + alphaNum ((2 ^ (k.1 + 1) * r.1 + 104) % 105))) := by
  decide +kernel

theorem totalGammaNum_table : ∀ r : Fin 105,
    r.1 % 3 ≠ 0 → r.1 % 5 ≠ 0 → r.1 % 7 ≠ 0 →
    totalGammaNum r.1 ≤ 1256000 := by
  decide +kernel

theorem alpha105_bounds (n : ℕ) : (1 : ℚ) / 32 ≤ alpha105 n ∧ alpha105 n ≤ 1 := by
  unfold alpha105
  have hb := alphaNum_bounds ⟨n % 105, Nat.mod_lt n (by decide)⟩
  have h1 : (64 : ℚ) ≤ (alphaNum (n % 105) : ℚ) := by exact_mod_cast hb.1
  have h2 : (alphaNum (n % 105) : ℚ) ≤ 2048 := by exact_mod_cast hb.2
  constructor <;> linarith

theorem validMod105_of_prime {q : ℕ} (hq : q.Prime) (hq7 : 7 < q)
    (h3 : ¬ 3 ∣ q + 1) (h5 : ¬ 5 ∣ q + 1) (h7 : ¬ 7 ∣ q + 1) :
    validMod105 q = true := by
  have nq3 : ¬ 3 ∣ q := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hq).mp hd; omega
  have nq5 : ¬ 5 ∣ q := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hq).mp hd; omega
  have nq7 : ¬ 7 ∣ q := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) hq).mp hd; omega
  unfold validMod105
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> omega

theorem step105_ge64 {c p : ℕ} (hc : 2 ≤ c) (hp64 : 64 * c ≤ p + 1) :
    (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤
      ((c : ℚ) + 1) / ((c : ℚ) - alpha105 c) := by
  have hcq : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hpq : 64 * (c : ℚ) ≤ (p : ℚ) + 1 := by exact_mod_cast hp64
  have ha := alpha105_bounds c
  have hB : ((p : ℚ) + 1) / ((p : ℚ) - 1) ≤ (64 * (c : ℚ)) / (64 * (c : ℚ) - 2) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hstep1 : (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤
      (1 + 1 / (c : ℚ)) * ((64 * (c : ℚ)) / (64 * (c : ℚ) - 2)) :=
    mul_le_mul_of_nonneg_left hB (by positivity)
  refine hstep1.trans ?_
  have e : (1 + 1 / (c : ℚ)) * ((64 * (c : ℚ)) / (64 * (c : ℚ) - 2)) =
      (64 * ((c : ℚ) + 1)) / (64 * (c : ℚ) - 2) := by
    have hc0 : (c : ℚ) ≠ 0 := by linarith
    have hd0 : 64 * (c : ℚ) - 2 ≠ 0 := by linarith
    field_simp
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem step105_pow2 {c p e : ℕ} (hc : 2 ≤ c) (he : e < 5) (hp_eq : p + 1 = 2 * 2 ^ e * c)
    (hvp : validMod105 p = true) :
    (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - alpha105 p)) ≤
      ((c : ℚ) + 1) / ((c : ℚ) - alpha105 c) := by
  have hmod : p % 105 = (2 * 2 ^ e * (c % 105) + 104) % 105 := by
    have h1 : p + 105 = 2 * 2 ^ e * c + 104 := by
      have : 1 ≤ 2 ^ e := Nat.one_le_two_pow
      omega
    calc p % 105 = (p + 105) % 105 := (Nat.add_mod_right p 105).symm
      _ = (2 * 2 ^ e * c + 104) % 105 := by rw [h1]
      _ = (2 * 2 ^ e * (c % 105) + 104) % 105 := by
        conv_lhs => rw [Nat.add_mod, Nat.mul_mod (2 * 2 ^ e) c]
        conv_rhs => rw [Nat.add_mod, Nat.mul_mod (2 * 2 ^ e) (c % 105), Nat.mod_mod]
  have hvp' : validMod105 ((2 * 2 ^ e * (c % 105) + 104) % 105) = true := by
    unfold validMod105 at hvp ⊢
    rwa [Nat.mod_mod, ← hmod]
  have htab := step105_table ⟨c % 105, Nat.mod_lt c (by decide)⟩ ⟨e, he⟩ hvp'
  rw [← hmod] at htab
  have htab_q : (2048 : ℚ) + (alphaNum (p % 105) : ℚ) ≤
      (2 * 2 ^ e : ℚ) * (alphaNum (c % 105) : ℚ) := by exact_mod_cast htab
  have hcq : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hK1 : (2 : ℚ) ≤ 2 * (2 : ℚ) ^ e := by
    have : (1 : ℚ) ≤ (2 : ℚ) ^ e := one_le_pow₀ (by norm_num)
    linarith
  have hp_q : (p : ℚ) + 1 = 2 * (2 : ℚ) ^ e * (c : ℚ) := by exact_mod_cast hp_eq
  have hac := alpha105_bounds c
  have hap := alpha105_bounds p
  have hp2 : (2 : ℚ) ≤ p := by nlinarith
  have ha_eq_c : alpha105 c = (alphaNum (c % 105) : ℚ) / 2048 := rfl
  have ha_eq_p : alpha105 p = (alphaNum (p % 105) : ℚ) / 2048 := rfl
  have h_ineq : 1 + alpha105 p ≤ 2 * (2 : ℚ) ^ e * alpha105 c := by
    rw [ha_eq_p, ha_eq_c]
    linarith
  have e1 : (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - alpha105 p)) =
      (2 * (2 : ℚ) ^ e * ((c : ℚ) + 1)) / ((p : ℚ) - alpha105 p) := by
    have hc0 : (c : ℚ) ≠ 0 := by linarith
    have hd0 : (p : ℚ) - alpha105 p ≠ 0 := by linarith
    rw [hp_q]
    field_simp
  rw [e1, div_le_div_iff₀ (by linarith) (by linarith)]
  have hdeg2 : 2 * (2 : ℚ) ^ e * ((c : ℚ) - alpha105 c) ≤ (p : ℚ) - alpha105 p := by linarith
  nlinarith

-- Section 3. Mod-105 N-leaf fiber bound and master inequality

def f105 (q : ℕ) : ℚ :=
  if validMod105 q then ((q : ℚ) + 1) / ((q : ℚ) - alpha105 q) else 1

theorem one_le_f105 {q : ℕ} (hq : 2 ≤ q) : 1 ≤ f105 q := by
  unfold f105
  split_ifs with hv
  · have hqq : (2 : ℚ) ≤ q := by exact_mod_cast hq
    have ha := alpha105_bounds q
    rw [le_div_iff₀ (by linarith)]
    linarith
  · exact le_refl 1

theorem combNat_spec {X Y t : ℚ} {a b : ℕ} (hY0 : 0 ≤ Y) (ht : 25000 ≤ t)
    (hX : X ≤ 1 + (a : ℚ) / 1000000 * (1 / t))
    (hY : Y ≤ 1 + (b : ℚ) / 1000000 * (1 / t)) :
    X * Y ≤ 1 + (combNat a b : ℚ) / 1000000 * (1 / t) := by
  have ht0 : 0 < t := by linarith
  have hinv_le : 1 / t ≤ 1 / 25000 := one_div_le_one_div_of_le (by norm_num) ht
  have hinv0 : 0 ≤ 1 / t := by positivity
  have hmul : X * Y ≤ (1 + (a : ℚ) / 1000000 * (1 / t)) * (1 + (b : ℚ) / 1000000 * (1 / t)) :=
    mul_le_mul hX hY hY0 (by positivity)
  refine hmul.trans ?_
  have hdiv_nat : a * b ≤ 25000000000 * ((a * b + 24999999999) / 25000000000) := by omega
  have hdiv_q : (a : ℚ) * (b : ℚ) ≤
      25000000000 * (((a * b + 24999999999) / 25000000000 : ℕ) : ℚ) := by exact_mod_cast hdiv_nat
  have hcomb_q : (combNat a b : ℚ) =
      (a : ℚ) + (b : ℚ) + (((a * b + 24999999999) / 25000000000 : ℕ) : ℚ) := by
    unfold combNat; push_cast; ring
  have hquad : ((a : ℚ) / 1000000 * (1 / t)) * ((b : ℚ) / 1000000 * (1 / t)) ≤
      (((a * b + 24999999999) / 25000000000 : ℕ) : ℚ) / 1000000 * (1 / t) := by
    have hstep1 : ((a : ℚ) / 1000000 * (1 / t)) * ((b : ℚ) / 1000000 * (1 / t)) =
        ((a : ℚ) * (b : ℚ) / 1000000000000 * (1 / t)) * (1 / t) := by ring
    rw [hstep1]
    have hstep2 : ((a : ℚ) * (b : ℚ) / 1000000000000 * (1 / t)) * (1 / t) ≤
        ((a : ℚ) * (b : ℚ) / 1000000000000 * (1 / 25000)) * (1 / t) := by
      refine mul_le_mul_of_nonneg_right ?_ hinv0
      exact mul_le_mul_of_nonneg_left hinv_le (by positivity)
    refine hstep2.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hinv0
    linarith
  rw [hcomb_q]
  linarith

theorem single_f105_le {u : ℕ} (hu : 25000 ≤ u) (k : Fin 6) :
    f105 (2 ^ (k.1 + 1) * u - 1) ≤
      1 + (gammaNum (u % 105) (k.1 + 1) : ℚ) / 1000000 * (1 / (u : ℚ)) := by
  have hk2 : 2 ≤ 2 ^ (k.1 + 1) := by
    rw [pow_succ']
    have : 1 ≤ 2 ^ k.1 := Nat.one_le_two_pow
    omega
  have hKu_ge : 50000 ≤ 2 ^ (k.1 + 1) * u :=
    le_trans (by decide : 50000 ≤ 2 * 25000) (Nat.mul_le_mul hk2 hu)
  have hmod : (2 ^ (k.1 + 1) * u - 1) % 105 = (2 ^ (k.1 + 1) * (u % 105) + 104) % 105 := by
    have h1 : (2 ^ (k.1 + 1) * u - 1) + 105 = 2 ^ (k.1 + 1) * u + 104 := by omega
    calc (2 ^ (k.1 + 1) * u - 1) % 105
        = ((2 ^ (k.1 + 1) * u - 1) + 105) % 105 := (Nat.add_mod_right _ 105).symm
      _ = (2 ^ (k.1 + 1) * u + 104) % 105 := by rw [h1]
      _ = (2 ^ (k.1 + 1) * (u % 105) + 104) % 105 := by
        conv_lhs => rw [Nat.add_mod, Nat.mul_mod (2 ^ (k.1 + 1)) u]
        conv_rhs => rw [Nat.add_mod, Nat.mul_mod (2 ^ (k.1 + 1)) (u % 105), Nat.mod_mod]
  have hv_eq : validMod105 (2 ^ (k.1 + 1) * u - 1) =
      validMod105 ((2 ^ (k.1 + 1) * (u % 105) + 104) % 105) := by
    unfold validMod105
    rw [hmod, Nat.mod_mod]
  unfold f105
  by_cases hv : validMod105 ((2 ^ (k.1 + 1) * (u % 105) + 104) % 105) = true
  · have hv0 : validMod105 (2 ^ (k.1 + 1) * u - 1) = true := hv_eq.trans hv
    rw [if_pos hv0]
    have htab := gammaNum_table ⟨u % 105, Nat.mod_lt u (by decide)⟩ k hv
    have ha_le : alphaNum ((2 ^ (k.1 + 1) * (u % 105) + 104) % 105) ≤ 2048 :=
      (alphaNum_bounds ⟨(2 ^ (k.1 + 1) * (u % 105) + 104) % 105, Nat.mod_lt _ (by decide)⟩).2
    have ha_eq : alpha105 (2 ^ (k.1 + 1) * u - 1) =
        (alphaNum ((2 ^ (k.1 + 1) * (u % 105) + 104) % 105) : ℚ) / 2048 := by
      unfold alpha105
      rw [hmod]
    rw [ha_eq]
    generalize alphaNum ((2 ^ (k.1 + 1) * (u % 105) + 104) % 105) = aN at htab ha_le ⊢
    generalize gammaNum (u % 105) (k.1 + 1) = g at htab ⊢
    generalize hK_def : 2 ^ (k.1 + 1) = K at htab hk2 hKu_ge ⊢
    clear hv hv0 hv_eq hmod hK_def
    have hdenom_pos : 2048 + aN < 25000 * 2048 * K := by omega
    have htab_q : (1000000 : ℚ) * 25000 * (2048 + (aN : ℚ)) ≤
        (g : ℚ) * (25000 * 2048 * (K : ℚ) - (2048 + (aN : ℚ))) := by
      have hcast : ((25000 * 2048 * K - (2048 + aN) : ℕ) : ℚ) =
          25000 * 2048 * (K : ℚ) - (2048 + (aN : ℚ)) := by
        rw [Nat.cast_sub hdenom_pos.le]
        push_cast
        ring
      have hq : ((1000000 * 25000 * (2048 + aN) : ℕ) : ℚ) ≤
          ((g * (25000 * 2048 * K - (2048 + aN)) : ℕ) : ℚ) := by exact_mod_cast htab
      push_cast at hq
      rw [hcast] at hq
      linarith
    have huq : (25000 : ℚ) ≤ (u : ℚ) := by exact_mod_cast hu
    have hKq : (2 : ℚ) ≤ (K : ℚ) := by exact_mod_cast hk2
    have hKu_q : (50000 : ℚ) ≤ (K : ℚ) * (u : ℚ) := by
      have : (50000 : ℚ) ≤ ((K * u : ℕ) : ℚ) := by exact_mod_cast hKu_ge
      push_cast at this
      exact this
    have haN_q : (aN : ℚ) ≤ 2048 := by exact_mod_cast ha_le
    have haN_nn : (0 : ℚ) ≤ (aN : ℚ) := Nat.cast_nonneg _
    have hg_nn : (0 : ℚ) ≤ (g : ℚ) := Nat.cast_nonneg _
    have hKu1 : ((K * u - 1 : ℕ) : ℚ) = (K : ℚ) * (u : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ K * u)]
      push_cast
      ring
    rw [hKu1]
    have hden1 : (0 : ℚ) < (K : ℚ) * (u : ℚ) - 1 - (aN : ℚ) / 2048 := by linarith
    have hd2_pos : (0 : ℚ) < 2048 * (K : ℚ) * (u : ℚ) - (2048 + (aN : ℚ)) := by linarith
    have heq_lhs : ((K : ℚ) * (u : ℚ) - 1 + 1) / ((K : ℚ) * (u : ℚ) - 1 - (aN : ℚ) / 2048) =
        1 + (2048 + (aN : ℚ)) / (2048 * (K : ℚ) * (u : ℚ) - (2048 + (aN : ℚ))) := by
      have hd1_ne : (K : ℚ) * (u : ℚ) - 1 - (aN : ℚ) / 2048 ≠ 0 := ne_of_gt hden1
      have hd2_ne : 2048 * (K : ℚ) * (u : ℚ) - (2048 + (aN : ℚ)) ≠ 0 := ne_of_gt hd2_pos
      rw [one_add_div hd2_ne, div_eq_div_iff hd1_ne hd2_ne]
      ring
    rw [heq_lhs]
    have hsub : (2048 + (aN : ℚ)) / (2048 * (K : ℚ) * (u : ℚ) - (2048 + (aN : ℚ))) ≤
        (g : ℚ) / 1000000 * (1 / (u : ℚ)) := by
      have heq_rhs : (g : ℚ) / 1000000 * (1 / (u : ℚ)) = (g : ℚ) / (1000000 * (u : ℚ)) := by ring
      rw [heq_rhs, div_le_div_iff₀ hd2_pos (by positivity)]
      have hid : 25000 * ((g : ℚ) * (2048 * (K : ℚ) * (u : ℚ) - (2048 + (aN : ℚ))) -
          (2048 + (aN : ℚ)) * (1000000 * (u : ℚ))) =
          (u : ℚ) * ((g : ℚ) * (25000 * 2048 * (K : ℚ) - (2048 + (aN : ℚ))) -
            1000000 * 25000 * (2048 + (aN : ℚ))) +
          ((u : ℚ) - 25000) * ((g : ℚ) * (2048 + (aN : ℚ))) := by ring
      have hterm1 : (0 : ℚ) ≤ (u : ℚ) * ((g : ℚ) * (25000 * 2048 * (K : ℚ) - (2048 + (aN : ℚ))) -
          1000000 * 25000 * (2048 + (aN : ℚ))) :=
        mul_nonneg (by positivity) (by linarith)
      have hterm2 : (0 : ℚ) ≤ ((u : ℚ) - 25000) * ((g : ℚ) * (2048 + (aN : ℚ))) :=
        mul_nonneg (by linarith) (by positivity)
      linarith
    linarith
  · have hv0 : ¬ (validMod105 (2 ^ (k.1 + 1) * u - 1) = true) := fun h => hv (hv_eq.symm.trans h)
    rw [if_neg hv0]
    have : (0 : ℚ) ≤ (gammaNum (u % 105) (k.1 + 1) : ℚ) / 1000000 * (1 / (u : ℚ)) := by positivity
    linarith

theorem tail_128_le {u : ℕ} (hu : 25000 ≤ u) :
    3 * ((128 * u : ℕ) : ℚ) / (3 * ((128 * u : ℕ) : ℚ) - 8) ≤
      1 + (20834 : ℚ) / 1000000 * (1 / (u : ℚ)) := by
  have huq : (25000 : ℚ) ≤ (u : ℚ) := by exact_mod_cast hu
  push_cast
  have heq_rhs : 1 + (20834 : ℚ) / 1000000 * (1 / (u : ℚ)) =
      (1000000 * (u : ℚ) + 20834) / (1000000 * (u : ℚ)) := by
    field_simp
  rw [heq_rhs, div_le_div_iff₀ (by linarith) (by positivity)]
  nlinarith

theorem fiber105 {u : ℕ} (hu : 25000 ≤ u) (hu3 : u % 3 ≠ 0) (hu5 : u % 5 ≠ 0) (hu7 : u % 7 ≠ 0)
    (β : ℕ → ℚ) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, 0 ≤ β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) ∧
      β q ≤ f105 q ∧ (q + 1) % 3 = 2 ∧ ∃ k, 1 ≤ k ∧ q + 1 = 2 ^ k * u) :
    ∏ q ∈ Q, β q ≤ 1 + (1256 : ℚ) / 1000 * (1 / (u : ℚ)) := by
  have hsplit := Finset.prod_filter_mul_prod_filter_not Q (fun q => q + 1 < 128 * u) β
  set Qs := Q.filter (fun q => q + 1 < 128 * u)
  set Qt := Q.filter (fun q => ¬ q + 1 < 128 * u)
  have hsmall_sub : Qs ⊆
      ({2 * u - 1, 4 * u - 1, 8 * u - 1, 16 * u - 1, 32 * u - 1, 64 * u - 1} : Finset ℕ) := by
    intro q hq
    obtain ⟨hqQ, hlt⟩ := Finset.mem_filter.mp hq
    obtain ⟨_, _, _, _, k, hk1, he⟩ := hQ q hqQ
    have hk7 : k < 7 := by
      by_contra hcon
      have hpow : 2 ^ 7 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 128 * u ≤ 2 ^ k * u := Nat.mul_le_mul_right u hpow
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    interval_cases k <;> omega
  have hsmall_le : ∏ q ∈ Qs, β q ≤
      f105 (2 * u - 1) * f105 (4 * u - 1) * f105 (8 * u - 1) *
        f105 (16 * u - 1) * f105 (32 * u - 1) * f105 (64 * u - 1) := by
    have h1 : ∏ q ∈ Qs, β q ≤ ∏ q ∈ Qs, f105 q :=
      Finset.prod_le_prod (fun q hq => (hQ q (Finset.mem_filter.mp hq).1).1)
        (fun q hq => (hQ q (Finset.mem_filter.mp hq).1).2.2.1)
    have h2 : ∏ q ∈ Qs, f105 q ≤
        ∏ q ∈ ({2 * u - 1, 4 * u - 1, 8 * u - 1, 16 * u - 1, 32 * u - 1, 64 * u - 1} : Finset ℕ),
          f105 q :=
      Finset.prod_le_prod_of_subset_of_one_le hsmall_sub
        (fun q hq => le_trans zero_le_one (one_le_f105 (by
          have hq' := hsmall_sub hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
          rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)))
        (fun q hq _ => one_le_f105 (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> omega))
    have hmem1 : 2 * u - 1 ∉ ({4 * u - 1, 8 * u - 1, 16 * u - 1, 32 * u - 1, 64 * u - 1} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have hmem2 : 4 * u - 1 ∉ ({8 * u - 1, 16 * u - 1, 32 * u - 1, 64 * u - 1} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have hmem3 : 8 * u - 1 ∉ ({16 * u - 1, 32 * u - 1, 64 * u - 1} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have hmem4 : 16 * u - 1 ∉ ({32 * u - 1, 64 * u - 1} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have hmem5 : 32 * u - 1 ∉ ({64 * u - 1} : Finset ℕ) := by
      simp only [Finset.mem_singleton]; omega
    refine h1.trans (h2.trans (le_of_eq ?_))
    rw [Finset.prod_insert hmem1, Finset.prod_insert hmem2, Finset.prod_insert hmem3,
      Finset.prod_insert hmem4, Finset.prod_insert hmem5, Finset.prod_singleton]
    ring
  have htail_le : ∏ q ∈ Qt, β q ≤ 1 + (20834 : ℚ) / 1000000 * (1 / (u : ℚ)) := by
    have h1 : ∏ q ∈ Qt, β q ≤ ∏ q ∈ Qt, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod (fun q hq => (hQ q (Finset.mem_filter.mp hq).1).1)
        (fun q hq => (hQ q (Finset.mem_filter.mp hq).1).2.1)
    have hq4 : ∀ q ∈ Qt, ∀ q' ∈ Qt, q < q' → 4 * (q + 1) ≤ q' + 1 := by
      intro q hq q' hq' hlt
      obtain ⟨_, _, _, h3, k, hk, he⟩ := hQ q (Finset.mem_filter.mp hq).1
      obtain ⟨_, _, _, h3', k', hk', he'⟩ := hQ q' (Finset.mem_filter.mp hq').1
      have hkk : k < k' := by
        by_contra hcon
        have hpow : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : 2 ^ k' * u ≤ 2 ^ k * u := Nat.mul_le_mul_right u hpow
        omega
      by_cases h1k : k' = k + 1
      · subst h1k
        rw [pow_succ] at he'
        have : q' + 1 = 2 * (q + 1) := by rw [he', he]; ring
        omega
      · have hpow : 2 ^ (k + 2) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : 2 ^ (k + 2) * u ≤ 2 ^ k' * u := Nat.mul_le_mul_right u hpow
        have e : 2 ^ (k + 2) * u = 4 * (2 ^ k * u) := by ring
        omega
    have hge : ∀ q ∈ Qt, 128 * u ≤ q + 1 := fun q hq => by
      have := (Finset.mem_filter.mp hq).2; omega
    have hqt := quad_tail Qt.card Qt (128 * u) rfl (by omega) hge hq4
    exact h1.trans (hqt.trans (tail_128_le hu))
  have hf1 := single_f105_le hu ⟨0, by decide⟩
  have hf2 := single_f105_le hu ⟨1, by decide⟩
  have hf3 := single_f105_le hu ⟨2, by decide⟩
  have hf4 := single_f105_le hu ⟨3, by decide⟩
  have hf5 := single_f105_le hu ⟨4, by decide⟩
  have hf6 := single_f105_le hu ⟨5, by decide⟩
  change f105 (2 * u - 1) ≤ _ at hf1
  change f105 (4 * u - 1) ≤ _ at hf2
  change f105 (8 * u - 1) ≤ _ at hf3
  change f105 (16 * u - 1) ≤ _ at hf4
  change f105 (32 * u - 1) ≤ _ at hf5
  change f105 (64 * u - 1) ≤ _ at hf6
  have huq : (25000 : ℚ) ≤ (u : ℚ) := by exact_mod_cast hu
  have nn_f : ∀ m, 2 ≤ m → 0 ≤ f105 m := fun m hm => le_trans zero_le_one (one_le_f105 hm)
  have nf1 : 0 ≤ f105 (2 * u - 1) := nn_f _ (by omega)
  have nf2 : 0 ≤ f105 (4 * u - 1) := nn_f _ (by omega)
  have nf3 : 0 ≤ f105 (8 * u - 1) := nn_f _ (by omega)
  have nf4 : 0 ≤ f105 (16 * u - 1) := nn_f _ (by omega)
  have nf5 : 0 ≤ f105 (32 * u - 1) := nn_f _ (by omega)
  have nf6 : 0 ≤ f105 (64 * u - 1) := nn_f _ (by omega)
  have hc0 : (1 : ℚ) ≤ 1 + (0 : ℚ) / 1000000 * (1 / (u : ℚ)) := by simp
  have hc1 := combNat_spec nf1 huq hc0 hf1
  rw [one_mul] at hc1
  have hc2 := combNat_spec nf2 huq hc1 hf2
  have hc3 := combNat_spec nf3 huq hc2 hf3
  have hc4 := combNat_spec nf4 huq hc3 hf4
  have hc5 := combNat_spec nf5 huq hc4 hf5
  have hc6 := combNat_spec nf6 huq hc5 hf6
  have nn_Qt : 0 ≤ ∏ q ∈ Qt, β q :=
    Finset.prod_nonneg fun q hq => (hQ q (Finset.mem_filter.mp hq).1).1
  have hprod_comb : (∏ q ∈ Qs, β q) * (∏ q ∈ Qt, β q) ≤
      1 + (totalGammaNum (u % 105) : ℚ) / 1000000 * (1 / (u : ℚ)) :=
    combNat_spec nn_Qt huq (hsmall_le.trans hc6) htail_le
  rw [← hsplit]
  refine hprod_comb.trans ?_
  have hr3 : (u % 105) % 3 ≠ 0 := by omega
  have hr5 : (u % 105) % 5 ≠ 0 := by omega
  have hr7 : (u % 105) % 7 ≠ 0 := by omega
  have htot := totalGammaNum_table ⟨u % 105, Nat.mod_lt u (by decide)⟩ hr3 hr5 hr7
  have htot_q : (totalGammaNum (u % 105) : ℚ) ≤ 1256000 := by exact_mod_cast htot
  have hinv0 : (0 : ℚ) ≤ 1 / (u : ℚ) := by positivity
  have hstep : (totalGammaNum (u % 105) : ℚ) / 1000000 ≤ (1256 : ℚ) / 1000 := by linarith
  have := mul_le_mul_of_nonneg_right hstep hinv0
  linarith

theorem nleaf105 {N : Finset ℕ} (hN : ∀ z ∈ N, z.Prime ∧ 25000 ≤ z)
    (hY5 : ∏ z ∈ N, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000)
    (β : ℕ → ℚ) (L : Finset ℕ)
    (hL : ∀ q ∈ L, 0 ≤ β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) ∧
      β q ≤ f105 q ∧ 2 ∣ q + 1 ∧ (q + 1) % 3 = 2 ∧
      (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) :
    ∏ q ∈ L, β q ≤ 1 / (1 - (1256 : ℚ) / 1000 * (1 / 24999)) := by
  have hu : ∀ q ∈ L, (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 0 ∧
      ¬ 2 ∣ (q + 1) / 2 ^ (q + 1).factorization 2 ∧ 1 ≤ (q + 1).factorization 2 ∧
      q + 1 = 2 ^ (q + 1).factorization 2 * ((q + 1) / 2 ^ (q + 1).factorization 2) :=
    fun q hq => by
      obtain ⟨_, _, _, h2, _, _, _⟩ := hL q hq
      have hN0 : q + 1 ≠ 0 := by omega
      exact ⟨(Nat.ordCompl_pos 2 hN0).ne', Nat.not_dvd_ordCompl Nat.prime_two hN0,
        Nat.prime_two.factorization_pos_of_dvd hN0 h2,
        (Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2).symm⟩
  rw [← Finset.prod_fiberwise_of_maps_to (g := fun q => (q + 1) / 2 ^ (q + 1).factorization 2)
    (t := L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2))
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  obtain ⟨U, hU⟩ : ∃ U : Finset ℕ, U = L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2) :=
    ⟨_, rfl⟩
  rw [← hU]
  have hU_props : ∀ u ∈ U, 25000 ≤ u ∧ u % 3 ≠ 0 ∧ u % 5 ≠ 0 ∧ u % 7 ≠ 0 ∧
      (u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) := fun u hu' => by
    rw [hU] at hu'
    obtain ⟨q, hq, hqu⟩ := Finset.mem_image.mp hu'
    obtain ⟨h0, hodd, hk, he⟩ := hu q hq
    obtain ⟨_, _, _, _, _, hne1, hc⟩ := hL q hq
    have hdvd : u ∣ q + 1 := hqu ▸ Nat.ordCompl_dvd (q + 1) 2
    rw [hqu] at h0 hodd hne1
    have hr : ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N := fun r hr hrd =>
      hc r hr (fun h2' => hodd (h2' ▸ hrd)) (hrd.trans hdvd)
    have hmem := hr _ (Nat.minFac_prime hne1) (Nat.minFac_dvd u)
    have hmin_ge := (hN _ hmem).2
    have hmin_le := Nat.minFac_le (Nat.pos_of_ne_zero h0)
    refine ⟨by omega, fun h30 => ?_, fun h50 => ?_, fun h70 => ?_, h0, hne1, hr⟩
    · have := (hN 3 (hr 3 (by norm_num) (Nat.dvd_of_mod_eq_zero h30))).2; omega
    · have := (hN 5 (hr 5 (by norm_num) (Nat.dvd_of_mod_eq_zero h50))).2; omega
    · have := (hN 7 (hr 7 (by norm_num) (Nat.dvd_of_mod_eq_zero h70))).2; omega
  refine (Finset.prod_le_prod (g := fun u : ℕ => 1 + (1256 : ℚ) / 1000 * (1 / (u : ℚ)))
    (fun u _ => Finset.prod_nonneg fun x hx => (hL x (Finset.mem_filter.mp hx).1).1)
    (fun u hu' => ?_)).trans ?_
  · obtain ⟨hu25, hu3, hu5, hu7, _⟩ := hU_props u hu'
    exact fiber105 hu25 hu3 hu5 hu7 β _ (fun q hq => by
      obtain ⟨hqL, hqu⟩ := Finset.mem_filter.mp hq
      obtain ⟨hnn, hB, hf, _, h3, _, _⟩ := hL q hqL
      obtain ⟨_, _, hk, he⟩ := hu q hqL
      exact ⟨hnn, hB, hf, h3, _, hk, by rw [← hqu]; exact he⟩)
  have hσ : ∑ u ∈ U, 1 / (u : ℚ) ≤ 1 / 24999 := by
    have h1U : 1 ∉ U := fun h => (hU_props 1 h).2.2.2.2.2.1 rfl
    have hs := smooth_recip N (fun z hz => (hN z hz).1) (insert 1 U) (fun u hu' => by
      rcases Finset.mem_insert.mp hu' with rfl | hu'
      · exact ⟨one_ne_zero, fun r hr hd => absurd (Nat.le_of_dvd one_pos hd) (by
          have := hr.two_le; omega)⟩
      · obtain ⟨_, _, _, _, h0, _, hr⟩ := hU_props u hu'
        exact ⟨h0, hr⟩)
    rw [Finset.sum_insert h1U] at hs
    simp only [Nat.cast_one, div_one] at hs
    have hp := prod_recip_25000 (fun z hz => (hN z hz).2) hY5
    linarith
  have hx0 : ∀ u ∈ U, (0 : ℚ) ≤ (1256 : ℚ) / 1000 * (1 / (u : ℚ)) := fun u _ => by positivity
  have hL1 := one_sub_sum_mul_prod_le U (fun u : ℕ => (1256 : ℚ) / 1000 * (1 / (u : ℚ))) hx0
  rw [← Finset.mul_sum] at hL1
  have hP0 : (0 : ℚ) ≤ ∏ u ∈ U, (1 + (1256 : ℚ) / 1000 * (1 / (u : ℚ))) :=
    Finset.prod_nonneg fun u hu' => by linarith [hx0 u hu']
  rw [le_div_iff₀ (by norm_num)]
  have hcmp : (1 : ℚ) - (1256 : ℚ) / 1000 * (1 / 24999) ≤
      1 - (1256 : ℚ) / 1000 * ∑ u ∈ U, 1 / (u : ℚ) := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hcmp hP0]

theorem masterU_105 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (125000 * 5000))
    (hN25 : ∀ z ∈ N, 25000 ≤ z)
    (hY5 : ∏ z ∈ N, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 48 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hleafβ : ∀ q ∈ P, (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 →
        (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) →
        β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - alpha105 q))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127)
    (h8 : 1 ≤ β 8191) (h17 : 1 ≤ β 131071) (h19 : 1 ≤ β 524287)
    (hfin : 281474976710657 / 281474976710656 * (β 3 * β 7 * β 31 * β 127) *
      (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) *
      ((1 + 1 / (125000 * 5000)) * (1 / (1 - (1256 : ℚ) / 1000 * (1 / 24999)))) < 2) :
    False := by
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child N
  have hK0 : 0 < K := K_pos hN hK
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hLP : ∀ q ∈ P.filter (fun q => g q ∉ P), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hsplit := Finset.prod_filter_mul_prod_filter_not (P.filter (fun q => g q ∉ P))
    (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1) β
  set D : ℚ := (1256 : ℚ) / 1000 * (1 / 24999)
  have hzleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      1 / (1 - D) := by
    refine nleaf105 (fun z hz => ⟨(hN z hz).1, hN25 z hz⟩) hY5 β _ (fun q hq => ?_)
    obtain ⟨hqL, hne⟩ := Finset.mem_filter.mp hq
    have hq_mem : q ∈ P := hLP q hqL
    have hqP := hP q hq_mem
    have h2 : 2 ∣ q + 1 := by
      rcases hqP.1.eq_two_or_odd with h | h
      · exact absurd h hqP.2
      · omega
    have hq_ge : 25000 ≤ q + 1 := by
      have hN0 : q + 1 ≠ 0 := by omega
      have hpos_u : 0 < (q + 1) / 2 ^ (q + 1).factorization 2 := Nat.ordCompl_pos 2 hN0
      have hr := Nat.minFac_prime hne
      have hrd : ((q + 1) / 2 ^ (q + 1).factorization 2).minFac ∣ q + 1 :=
        (Nat.minFac_dvd _).trans (Nat.ordCompl_dvd (q + 1) 2)
      have hr2 : ((q + 1) / 2 ^ (q + 1).factorization 2).minFac ≠ 2 := fun h2' => by
        have hd2 := Nat.minFac_dvd ((q + 1) / 2 ^ (q + 1).factorization 2)
        rw [h2'] at hd2
        exact Nat.not_dvd_ordCompl Nat.prime_two hN0 hd2
      have hrN := hleaf q hqL _ hr hr2 hrd
      have hr25 := hN25 _ hrN
      have hrle := Nat.le_of_dvd (by omega) hrd
      omega
    have hn3 : ¬ 3 ∣ q + 1 := fun h3 => by have := T3 q hq_mem h3; omega
    have hn5 : ¬ 5 ∣ q + 1 := fun h5 => by have := T5 q hq_mem h5; omega
    have hn7 : ¬ 7 ∣ q + 1 := fun h7 => by have := T7 q hq_mem h7; omega
    have hval : validMod105 q = true := validMod105_of_prime hqP.1 (by omega) hn3 hn5 hn7
    have hf : β q ≤ f105 q := by
      unfold f105
      rw [if_pos hval]
      exact hleafβ q hq_mem hne (hleaf q hqL)
    have hq3 : ¬ 3 ∣ q := fun h3 => by
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hqP.1).mp h3
      omega
    exact ⟨(hβpos q hq_mem).le, (hB q hq_mem).2, hf, h2, by omega,
      hne, hleaf q hqL⟩
  have hmleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => ¬ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) := by
    refine mersenne_bound19 β _ (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => ?_)
      (fun q hq => ⟨hβpos q (hLP q (Finset.mem_filter.mp hq).1),
        (hB q (hLP q (Finset.mem_filter.mp hq).1)).2⟩) h1 h8 h17 h19
    obtain ⟨hqL, hzd⟩ := Finset.mem_filter.mp hq
    have h1' : (q + 1) / 2 ^ (q + 1).factorization 2 = 1 := not_not.mp hzd
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    rw [h1', mul_one] at hmul
    exact ⟨(q + 1).factorization 2, hmul.symm⟩
  have hNL0 : (0 : ℚ) ≤ 1 / (1 - D) := by dsimp only [D]; norm_num
  have hprodL : ∏ q ∈ P.filter (fun q => g q ∉ P), β q ≤
      (1 / (1 - D)) * ((β 3 * β 7 * β 31 * β 127) *
        (β 8191 * β 131071 * β 524287 * (536870912 / 536870911))) := by
    rw [← hsplit]
    refine mul_le_mul hzleaves hmleaves ?_ hNL0
    exact Finset.prod_nonneg fun q hq =>
      (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h
      exact h
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
    have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [e]
    field_simp
    rw [pow_succ] at hcast
    linarith
  have hT : 1 + 1 / (2 : ℚ) ^ m ≤ 281474976710657 / 281474976710656 := by
    have h2 : (2 : ℚ) ^ 48 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have hinv : 1 / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ 48 := one_div_le_one_div_of_le (by positivity) h2
    have h48 : (2 : ℚ) ^ 48 = 281474976710656 := by norm_num
    rw [h48] at hinv
    linarith
  have hP0 : (0 : ℚ) ≤ ∏ p ∈ P, (1 + 1 / (p : ℚ)) := Finset.prod_nonneg fun p _ => by positivity
  have hP_le : ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤
      (1 / (1 - D)) * ((β 3 * β 7 * β 31 * β 127) *
        (β 8191 * β 131071 * β 524287 * (536870912 / 536870911))) :=
    hpath.trans hprodL
  have hstep1 : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤
      281474976710657 / 281474976710656 * (1 + 1 / (125000 * 5000)) :=
    mul_le_mul hT hKr (div_nonneg (Nat.cast_nonneg _) hKq.le) (by norm_num)
  have hstep2 : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤
      (281474976710657 / 281474976710656 * (1 + 1 / (125000 * 5000))) *
        ((1 / (1 - D)) * ((β 3 * β 7 * β 31 * β 127) *
          (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)))) :=
    mul_le_mul hstep1 hP_le hP0 (by norm_num)
  dsimp only [D] at hstep2
  linarith

-- Section 4. Closing H3 in a single weight call

theorem close_H3 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hPN : ∀ p ∈ P, p ∉ N)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (125000 * 5000)) (hKK1 : K ≤ K')
    (hNb : ∀ z ∈ N, 2100 ≤ z) (hN25 : ∀ z ∈ N, 25000 ≤ z)
    (hY5 : ∏ z ∈ N, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 48 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h607 : 607 ∈ P) (h3967 : 3967 ∈ P) (h8191 : 8191 ∈ P)
    (h126 : 126943 ∈ P) (h262 : 262111 ∈ P) (_h131 : 131071 ∈ P) (h524 : 524287 ∈ P)
    (h19423 : 19423 ∉ P) :
    False := by
  obtain ⟨S1, -, S2, -, -, S4b, -, -⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by have := hs 127 h (by norm_num); omega
  have h3967N : 3967 ∉ N := fun h => by have := hN25 3967 h; omega
  have h8191N : 8191 ∉ N := fun h => by have := hN25 8191 h; omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T19 : ∀ p ∈ P, 19 ∣ p + 1 → p = 607 := fun p hp hd =>
    S2 19 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 607 h607 hd (by norm_num)
  have T31 : ∀ p ∈ P, 31 ∣ p + 1 → p = 3967 := fun p hp hd =>
    S2 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 3967 h3967 hd (by norm_num)
  have T3967 : ∀ p ∈ P, 3967 ∣ p + 1 → p = 126943 := fun p hp hd =>
    S2 3967 (by norm_num) (by norm_num) h3967N p hp 126943 h126 hd (by decide)
  have T8191 : ∀ p ∈ P, 8191 ∣ p + 1 → p = 262111 := fun p hp hd =>
    S2 8191 (by norm_num) (by norm_num) h8191N p hp 262111 h262 hd (by decide)
  have gap := gap9_8191 hP hN hK hKK1 E m3 m5 m7 m19 m31 h223 h607 h3967 h8191
  have fac : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      25000 ≤ r ∨ (r ∉ N ∧ (r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨
        r = 3967 ∨ r = 8191 ∨ 13215 ≤ r)) := by
    intro p hp r hr hr2 hrd
    by_cases hrN : r ∈ N
    · exact Or.inl (hN25 r hrN)
    · right
      refine ⟨hrN, ?_⟩
      have hrP := S1 r hr hr2 hrN p hp hrd
      by_cases e3 : r = 3; · exact Or.inl e3
      by_cases e5 : r = 5; · exact Or.inr (Or.inl e5)
      by_cases e7 : r = 7; · exact Or.inr (Or.inr (Or.inl e7))
      by_cases e19 : r = 19; · exact Or.inr (Or.inr (Or.inr (Or.inl e19)))
      by_cases e31 : r = 31; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e31))))
      by_cases e223 : r = 223; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e223)))))
      by_cases e607 : r = 607; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e607))))))
      by_cases e3967 : r = 3967; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e3967)))))))
      by_cases e8191 : r = 8191; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e8191))))))))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (gap r hrP e3 e5 e7 e19 e31 e223 e607 e3967 e8191)))))))))
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (16043010 / 16043008)))) else
      if p = 5 then 6 / 5 * (20 / 19 * (608 / 607 * (16043010 / 16043008))) else
      if p = 19 then 20 / 19 * (608 / 607 * (16043010 / 16043008)) else
      if p = 607 then 608 / 607 * (16043010 / 16043008) else
      if p = 7 then 8 / 7 * (224 / 223 * (5893890 / 5893888)) else
      if p = 223 then 224 / 223 * (5893890 / 5893888) else
      if p = 31 then 32 / 31 * (3968 / 3967 * (126944 / 126943 * (16248704 / 16248702))) else
      if p = 3967 then 3968 / 3967 * (126944 / 126943 * (16248704 / 16248702)) else
      if p = 126943 then 126944 / 126943 * (16248704 / 16248702) else
      if p = 127 then 1 else
      if p = 8191 then 8192 / 8191 * (262112 / 262111 * (524222 / 524221 * (13855161030 / 13855161028))) else
      if p = 262111 then 262112 / 262111 * (524222 / 524221 * (13855161030 / 13855161028)) else
      if p = 524221 then 524222 / 524221 * (13855161030 / 13855161028) else
      if p = 131071 then 131072 / 131071 * (4194272 / 4194270) else
      if p = 524287 then 524288 / 524287 * (1048574 / 1048573 * (2147477504 / 2147477502)) else
      if p = 1048573 then 1048574 / 1048573 * (2147477504 / 2147477502) else
      ((p : ℚ) + 1) / ((p : ℚ) - alpha105 p) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (16043010 / 16043008)))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (608 / 607 * (16043010 / 16043008))) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (608 / 607 * (16043010 / 16043008)) := by rw [hβ]; norm_num
  have b607 : β 607 = 608 / 607 * (16043010 / 16043008) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (5893890 / 5893888)) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (5893890 / 5893888) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (3968 / 3967 * (126944 / 126943 * (16248704 / 16248702))) := by rw [hβ]; norm_num
  have b3967 : β 3967 = 3968 / 3967 * (126944 / 126943 * (16248704 / 16248702)) := by rw [hβ]; norm_num
  have b126 : β 126943 = 126944 / 126943 * (16248704 / 16248702) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (262112 / 262111 * (524222 / 524221 * (13855161030 / 13855161028))) := by rw [hβ]; norm_num
  have b262 : β 262111 = 262112 / 262111 * (524222 / 524221 * (13855161030 / 13855161028)) := by rw [hβ]; norm_num
  have b524221 : β 524221 = 524222 / 524221 * (13855161030 / 13855161028) := by rw [hβ]; norm_num
  have b131071 : β 131071 = 131072 / 131071 * (4194272 / 4194270) := by rw [hβ]; norm_num
  have b524287 : β 524287 = 524288 / 524287 * (1048574 / 1048573 * (2147477504 / 2147477502)) := by rw [hβ]; norm_num
  have b1048573 : β 1048573 = 1048574 / 1048573 * (2147477504 / 2147477502) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 607 → c ≠ 7 → c ≠ 223 → c ≠ 31 → c ≠ 3967 →
      c ≠ 126943 → c ≠ 127 → c ≠ 8191 → c ≠ 262111 → c ≠ 524221 → c ≠ 131071 → c ≠ 524287 →
      c ≠ 1048573 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - alpha105 c) :=
    fun c e3 e5 e19 e607 e7 e223 e31 e3967 e126 e127 e8191 e262 e524221 e131 e524 e104 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e607, if_neg e7, if_neg e223, if_neg e31,
        if_neg e3967, if_neg e126, if_neg e127, if_neg e8191, if_neg e262, if_neg e524221,
        if_neg e131, if_neg e524, if_neg e104]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3; · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5; · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19; · subst e19; rw [b19]; norm_num
    by_cases e607 : p = 607; · subst e607; rw [b607]; norm_num
    by_cases e7 : p = 7; · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223; · subst e223; rw [b223]; norm_num
    by_cases e31 : p = 31; · subst e31; rw [b31]; norm_num
    by_cases e3967 : p = 3967; · subst e3967; rw [b3967]; norm_num
    by_cases e126 : p = 126943; · subst e126; rw [b126]; norm_num
    by_cases e127 : p = 127; · subst e127; exact absurd hp h127
    by_cases e8191 : p = 8191; · subst e8191; rw [b8191]; norm_num
    by_cases e262 : p = 262111; · subst e262; rw [b262]; norm_num
    by_cases e524221 : p = 524221; · subst e524221; rw [b524221]; norm_num
    by_cases e131 : p = 131071; · subst e131; rw [b131071]; norm_num
    by_cases e524 : p = 524287; · subst e524; rw [b524287]; norm_num
    by_cases e104 : p = 1048573; · subst e104; rw [b1048573]; norm_num
    rw [bd p e3 e5 e19 e607 e7 e223 e31 e3967 e126 e127 e8191 e262 e524221 e131 e524 e104]
    have hpq : (2 : ℚ) ≤ p := by exact_mod_cast (hP p hp).1.two_le
    have ha := alpha105_bounds p
    constructor
    · have e1 : 1 + 1 / (p : ℚ) = ((p : ℚ) + 1) / (p : ℚ) := by field_simp
      rw [e1, div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    · rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
  have hleafβ : ∀ q ∈ P, (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 →
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) →
      β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - alpha105 q) := by
    intro q hq hne1 hqN
    have hq_ge : 25000 ≤ q + 1 := by
      have hN0 : q + 1 ≠ 0 := by omega
      have hr := Nat.minFac_prime hne1
      have hrd : ((q + 1) / 2 ^ (q + 1).factorization 2).minFac ∣ q + 1 :=
        (Nat.minFac_dvd _).trans (Nat.ordCompl_dvd (q + 1) 2)
      have hr2 : ((q + 1) / 2 ^ (q + 1).factorization 2).minFac ≠ 2 := fun h2' => by
        have hd2 := Nat.minFac_dvd ((q + 1) / 2 ^ (q + 1).factorization 2)
        rw [h2'] at hd2
        exact Nat.not_dvd_ordCompl Nat.prime_two hN0 hd2
      have hr25 := hN25 _ (hqN _ hr hr2 hrd)
      have hrle := Nat.le_of_dvd (by omega) hrd
      omega
    have e3 : q ≠ 3 := by omega
    have e5 : q ≠ 5 := by omega
    have e19 : q ≠ 19 := by omega
    have e607 : q ≠ 607 := by omega
    have e7 : q ≠ 7 := by omega
    have e223 : q ≠ 223 := by omega
    have e31 : q ≠ 31 := by omega
    have e3967 : q ≠ 3967 := by omega
    have e127 : q ≠ 127 := by omega
    have e8191 : q ≠ 8191 := by omega
    have e126 : q ≠ 126943 := fun h => by
      subst h
      have := hN25 3967 (hqN 3967 (by norm_num) (by decide) (by decide)); omega
    have e262 : q ≠ 262111 := fun h => by
      subst h
      have := hN25 8191 (hqN 8191 (by norm_num) (by decide) (by decide)); omega
    have e524221 : q ≠ 524221 := fun h => by
      subst h
      exact hPN 262111 h262 (hqN 262111 (hP 262111 h262).1 (by decide) (by decide))
    have e131 : q ≠ 131071 := fun h => by
      subst h
      apply hne1
      rw [show 131071 + 1 = 2 ^ 17 by norm_num,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
      norm_num
    have e524 : q ≠ 524287 := fun h => by
      subst h
      apply hne1
      rw [show 524287 + 1 = 2 ^ 19 by norm_num,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
      norm_num
    have e104 : q ≠ 1048573 := fun h => by
      subst h
      exact hPN 524287 h524 (hqN 524287 (hP 524287 h524).1 (by decide) (by decide))
    rw [bd q e3 e5 e19 e607 e7 e223 e31 e3967 e126 e127 e8191 e262 e524221 e131 e524 e104]
  refine masterU_105 hP hN hK hKr hN25 hY5 E hm T3 T5 T7 β hB hleafβ ?_ ?_ ?_ ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3; · subst e3; obtain rfl : p = 5 := T3 p hp hd; rw [b3, b5]; norm_num
    by_cases e5 : c = 5; · subst e5; obtain rfl : p = 19 := T5 p hp hd; rw [b5, b19]; norm_num
    by_cases e19 : c = 19; · subst e19; obtain rfl : p = 607 := T19 p hp hd; rw [b19, b607]; norm_num
    by_cases e607 : c = 607
    · subst e607
      have hge : 16043009 ≤ p := T607_16043009 (hP p hp).1 hd
        (S4b 607 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd
            by_cases e3967 : r = 3967
            · subst e3967; obtain rfl := T3967 p hp hrd; norm_num at hd
            · omega)
        (fun h => by
          have := gap 1213 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num); omega)
        (fun h => h19423 (h ▸ hp))
        (fun h => by
          have := T8191 9943873 (h ▸ hp) (by decide)
          omega)
      rw [b607]
      exact step_ge (t := 16043009) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7; · subst e7; obtain rfl : p = 223 := T7 p hp hd; rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      have hge : 5893889 ≤ p := T223_5893889 (hP p hp).1 hd
        (S4b 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd
            by_cases e3967 : r = 3967
            · subst e3967; obtain rfl := T3967 p hp hrd; norm_num at hd
            · omega)
        (fun h => by
          have := gap 1783 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num); omega)
      rw [b223]
      exact step_ge (t := 5893889) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31; · subst e31; obtain rfl : p = 3967 := T31 p hp hd; rw [b31, b3967]; norm_num
    by_cases e3967 : c = 3967; · subst e3967; obtain rfl : p = 126943 := T3967 p hp hd; rw [b3967, b126]; norm_num
    by_cases e126 : c = 126943
    · subst e126
      have hge : 16248703 ≤ p := T126943_13215 (hP p hp).1 hd
        (S4b 126943 (hP 126943 hc).1 (by norm_num) (hPN 126943 hc) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd; omega)
      rw [b126]
      exact step_ge (t := 16248703) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127; · subst e127; exact absurd hc h127
    by_cases e8191 : c = 8191; · subst e8191; obtain rfl : p = 262111 := T8191 p hp hd; rw [b8191, b262]; norm_num
    by_cases e262 : c = 262111
    · subst e262
      by_cases ep : p = 524221
      · subst ep; rw [b262, b524221]; norm_num
      · have hge : 6927593729 ≤ p := T262111_no524 (hP p hp).1 hd
          (S4b 262111 (hP 262111 hc).1 (by norm_num) (hPN 262111 hc) p hp)
          (fun r hr hr2 hrd => by
            rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
            · omega
            · have := hmin r hr hr2 hrN hrd; omega)
          ep
        rw [b262]
        exact step_ge (t := 6927593729) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e524221 : c = 524221
    · subst e524221
      have hge : 13855161029 ≤ p := T524221_13215 (hP p hp).1 hd
        (S4b 524221 (hP 524221 hc).1 (by norm_num) (hPN 524221 hc) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd; omega)
      rw [b524221]
      exact step_ge (t := 13855161029) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e131 : c = 131071
    · subst e131
      have hge : 4194271 ≤ p := T131071_13215 (hP p hp).1 hd
        (S4b 131071 (hP 131071 hc).1 (by norm_num) (hPN 131071 hc) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd; omega)
      rw [b131071]
      exact step_ge (t := 4194271) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e524 : c = 524287
    · subst e524
      by_cases ep : p = 1048573
      · subst ep; rw [b524287, b1048573]; norm_num
      · have hge : 16777183 ≤ p := T524287_no104 (hP p hp).1 hd
          (S4b 524287 (hP 524287 hc).1 (by norm_num) (hPN 524287 hc) p hp)
          (fun r hr hr2 hrd => by
            rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
            · omega
            · have := hmin r hr hr2 hrN hrd; omega)
          ep
        rw [b524287]
        exact step_ge (t := 16777183) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e104 : c = 1048573
    · subst e104
      have hge : 2147477503 ≤ p := T1048573_13215 (hP p hp).1 hd
        (S4b 1048573 (hP 1048573 hc).1 (by norm_num) (hPN 1048573 hc) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd; omega)
      rw [b1048573]
      exact step_ge (t := 2147477503) (by norm_num) hge (hB p hp).2 (by norm_num)
    -- Remaining case: c >= 13215 outside E_set, governed by mod-105 Cunningham weights
    have hc_ge : 13215 ≤ c := gap c hc e3 e5 e7 e19 e31 e223 e607 e3967 e8191
    rw [bd c e3 e5 e19 e607 e7 e223 e31 e3967 e126 e127 e8191 e262 e524221 e131 e524 e104]
    have hcop2c : Nat.Coprime 2 c :=
      (Nat.coprime_primes Nat.prime_two (hP c hc).1).mpr (Ne.symm (hP c hc).2)
    obtain ⟨e, m_odd, hmo, hj⟩ := split_odd (hP p hp).1 (hP p hp).2 hcop2c hd
    by_cases hm1 : m_odd = 1
    · subst hm1; rw [mul_one] at hj
      by_cases he5 : 5 ≤ e
      · have hpow : 32 ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num : 0 < 2) he5
        have hp64 : 64 * c ≤ p + 1 := by rw [hj]; nlinarith
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 (by positivity)).trans
          (step105_ge64 (by omega) hp64)
      · have he_lt : e < 5 := by omega
        have he_pos : 1 ≤ 2 ^ e := Nat.one_le_two_pow
        have hp_ge : 26429 ≤ p := by nlinarith
        have hc_odd : c % 2 = 1 := by
          rcases (hP c hc).1.eq_two_or_odd with h2c | hoddc
          · exact absurd h2c (hP c hc).2
          · exact hoddc
        have hp_eq : p + 1 = 2 * 2 ^ e * c := by rw [hj]; ring
        have pe3 : p ≠ 3 := by omega
        have pe5 : p ≠ 5 := by omega
        have pe19 : p ≠ 19 := by omega
        have pe607 : p ≠ 607 := by omega
        have pe7 : p ≠ 7 := by omega
        have pe223 : p ≠ 223 := by omega
        have pe31 : p ≠ 31 := by omega
        have pe3967 : p ≠ 3967 := by omega
        have pe127 : p ≠ 127 := by omega
        have pe8191 : p ≠ 8191 := by omega
        have pe126 : p ≠ 126943 := by intro h; subst h; interval_cases e <;> omega
        have pe262 : p ≠ 262111 := by intro h; subst h; interval_cases e <;> omega
        have pe524221 : p ≠ 524221 := by intro h; subst h; interval_cases e <;> omega
        have pe131 : p ≠ 131071 := by intro h; subst h; interval_cases e <;> omega
        have pe524 : p ≠ 524287 := by intro h; subst h; interval_cases e <;> omega
        have pe104 : p ≠ 1048573 := by intro h; subst h; interval_cases e <;> omega
        rw [bd p pe3 pe5 pe19 pe607 pe7 pe223 pe31 pe3967 pe126 pe127 pe8191 pe262 pe524221
          pe131 pe524 pe104]
        have hn3 : ¬ 3 ∣ p + 1 := fun h3 => by have := T3 p hp h3; omega
        have hn5 : ¬ 5 ∣ p + 1 := fun h5 => by have := T5 p hp h5; omega
        have hn7 : ¬ 7 ∣ p + 1 := fun h7 => by have := T7 p hp h7; omega
        have hvp : validMod105 p = true :=
          validMod105_of_prime (hP p hp).1 (by omega) hn3 hn5 hn7
        exact step105_pow2 (by omega) he_lt hp_eq hvp
    · obtain ⟨r, k, hr, hr2, rfl, hk⟩ := odd_prime_factor hmo hm1
      have hrp : r ∣ p + 1 := ⟨2 * c * 2 ^ e * k, by rw [hj]; ring⟩
      have hr_ge : 13215 ≤ r := by
        by_cases hrN : r ∈ N
        · have := hN25 r hrN; omega
        · have := hmin r hr hr2 hrN hrp; omega
      have he0 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
      have hrk : 32 ≤ 2 ^ e * (r * k) :=
        le_trans (by omega : 32 ≤ r)
          (le_trans (Nat.le_mul_of_pos_right r hk) (Nat.le_mul_of_pos_left _ he0))
      have hp64 : 64 * c ≤ p + 1 := by
        have hmul : 2 * c * 32 ≤ 2 * c * (2 ^ e * (r * k)) := Nat.mul_le_mul_left _ hrk
        omega
      exact (mul_le_mul_of_nonneg_left (hB p hp).2 (by positivity)).trans
        (step105_ge64 (by omega) hp64)
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b8191]; norm_num
  · rw [b131071]; norm_num
  · rw [b524287]; norm_num
  · rw [b3, b7, b31, b127, b8191, b131071, b524287]; norm_num

end Erdos1052H1R1H3Proof

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
  refine ⟨0, fun n h _ S hS hadm1 hadm2 h3 h5 h7 h19 _ h31 h223 h607 h3967 h48
    hthin hge h8191 _ _ hn19 h126 h126n h262 h262n h131 h131n h524 h524n _ hgap3 _ _ _ _ _ => ?_⟩
  exfalso
  open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main in
  open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main in
  open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7 in
  open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9 in
  open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.Erdos1052C19 in
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by norm_num) h48)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨((hS z).mp hz).1, hadm1 z hz⟩
  have hNb := adm_ge_2100 hNS hadm2
  obtain ⟨K, K', P, hP, hK, hKK1, hKr0, E, hmem⟩ := setup7 h hS h2
  have hPN : ∀ p ∈ P, p ∉ S := fun p hp => ((hmem p).mp hp).2.2.2
  have hKr : (K' : ℚ) / K ≤ 1 + 1 / (125000 * 5000) := hKr0.trans (kk_bound_25000 hge hthin)
  obtain ⟨-, -, S2, -, -, -, -, -⟩ := facts hP hK E
  have mem : ∀ q, q.Prime → q ∣ n → q < 25000 → q ≠ 2 → q ∈ P := fun q hq hqn hlt hq2 =>
    (hmem q).mpr ⟨hq, hq2, hqn, fun hx => absurd (hge q hx) (not_le.mpr hlt)⟩
  have m3 := mem 3 (by norm_num) h3 (by norm_num) (by norm_num)
  have m5 := mem 5 (by norm_num) h5 (by norm_num) (by norm_num)
  have m7 := mem 7 (by norm_num) h7 (by norm_num) (by norm_num)
  have m19 := mem 19 (by norm_num) h19 (by norm_num) (by norm_num)
  have m31 := mem 31 (by norm_num) h31 (by norm_num) (by norm_num)
  have m223 := mem 223 (by norm_num) h223 (by norm_num) (by norm_num)
  have m607 := mem 607 (by norm_num) h607 (by norm_num) (by norm_num)
  have m3967 := mem 3967 (by norm_num) h3967 (by norm_num) (by norm_num)
  have m8191 := mem 8191 (by norm_num) h8191 (by norm_num) (by norm_num)
  have m126 : 126943 ∈ P := (hmem 126943).mpr
    ⟨by norm_num, by norm_num, h126, fun hx => h126n ((hS 126943).mp hx).2.2⟩
  have m262 : 262111 ∈ P := (hmem 262111).mpr
    ⟨by norm_num, by norm_num, h262, fun hx => h262n ((hS 262111).mp hx).2.2⟩
  have m131 : 131071 ∈ P := (hmem 131071).mpr
    ⟨by norm_num, by norm_num, h131, fun hx => h131n ((hS 131071).mp hx).2.2⟩
  have m524 : 524287 ∈ P := (hmem 524287).mpr
    ⟨by norm_num, by norm_num, h524, fun hx => h524n ((hS 524287).mp hx).2.2⟩
  have n19423 : 19423 ∉ P := fun hx => hn19 ((hmem 19423).mp hx).2.2.1
  have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
    S2 3 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 5 m5 hd (by norm_num)
  have T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19 := fun p hp hd =>
    S2 5 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 19 m19 hd (by norm_num)
  have hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 := fun q hq hlt => by
    obtain ⟨hqp, hq2, hqn, _⟩ := (hmem q).mp hq
    rcases hgap3 q hqp hqn (lt_trans hlt (by norm_num)) with e | e | e | e | e | e | e | e | e | e
    · exact absurd e hq2
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr e)))
    · exact absurd (e ▸ hlt) (by norm_num)
    · exact absurd (e ▸ hlt) (by norm_num)
    · exact absurd (e ▸ hlt) (by norm_num)
    · exact absurd (e ▸ hlt) (by norm_num)
  exact Erdos1052H1R1H3Proof.close_H3 hP hPN hNS hK hKr hKK1 hNb hge hthin E h48 T3 T5 hs
    m3 m5 m7 m19 m31 m223 m607 m3967 m8191 m126 m262 m131 m524 n19423
