import OMAStatements.S_oeis_a381015
import Mathlib

namespace OMA.A381015P
open OMA.S_oeis_a381015

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

lemma v2_of_mod4 (y : ℕ) (h : y % 4 = 2) : padicValNat 2 y = 1 := by
  have e : y = 2 * (y / 2) := by omega
  rw [e, padicValNat.mul (by norm_num) (by omega), padicValNat.self (by norm_num),
    padicValNat.eq_zero_of_not_dvd (by omega)]

lemma L2 (x m : ℕ) (hx1 : 1 < x) (hx : x % 4 = 1) (hm : m ≠ 0) :
    padicValNat 2 (x ^ m - 1) = padicValNat 2 (x - 1) + padicValNat 2 m := by
  have h := padicValNat.pow_two_sub_pow (x := x) (y := 1) hx1 (by omega) (by omega)
    (n := 2 * m) (by omega) (even_two_mul m)
  rw [one_pow] at h
  have hxm : x ^ m % 4 = 1 := by rw [Nat.pow_mod, hx]; simp
  have hlt : 1 < x ^ m := Nat.one_lt_pow hm hx1
  obtain ⟨t, ht⟩ : ∃ t, x ^ m = t + 1 := ⟨x ^ m - 1, by omega⟩
  have e : x ^ (2 * m) - 1 = (x ^ m - 1) * (x ^ m + 1) := by
    rw [mul_comm 2 m, pow_mul, ht]
    have : (t + 1) ^ 2 = t * (t + 2) + 1 := by ring
    rw [this]; simp
  rw [e, padicValNat.mul (by omega) (by omega), v2_of_mod4 (x ^ m + 1) (by omega),
    v2_of_mod4 (x + 1) (by omega), padicValNat.mul (by norm_num) hm,
    padicValNat.self (by norm_num)] at h
  omega

lemma tower_odd (a : ℕ) (ha : Odd a) : ∀ h, Odd (tower a h)
  | 0 => by simp [tower]
  | h + 1 => by simp only [tower]; exact ha.pow

lemma tower_lt (a : ℕ) (ha : 1 < a) : ∀ h, tower a h < tower a (h + 1)
  | 0 => by simp [tower]; exact ha
  | h + 1 => by
    show a ^ tower a h < a ^ tower a (h + 1)
    exact Nat.pow_lt_pow_right ha (tower_lt a ha h)

lemma agree_eq (a h : ℕ) : agreeingDigits a h =
    min (padicValNat 2 (tower a (h + 1) - tower a h))
      (padicValNat 5 (tower a (h + 1) - tower a h)) := by
  simp only [agreeingDigits]
  rw [Nat.factorization_def _ Nat.prime_two, Nat.factorization_def _ (by norm_num : Nat.Prime 5)]

lemma step (a : ℕ) (ha : 1 < a) (hodd : Odd a) (h5 : ¬ 5 ∣ a) (h5' : 5 ∣ a - 1) (h : ℕ) :
    padicValNat 2 (tower a (h + 1 + 1) - tower a (h + 1)) + 1 =
      padicValNat 2 (a + 1) + padicValNat 2 (a - 1) +
        padicValNat 2 (tower a (h + 1) - tower a h) ∧
    padicValNat 5 (tower a (h + 1 + 1) - tower a (h + 1)) =
      padicValNat 5 (a - 1) + padicValNat 5 (tower a (h + 1) - tower a h) := by
  have hlt := tower_lt a ha h
  have hE : Even (tower a (h + 1) - tower a h) :=
    Nat.Odd.sub_odd (tower_odd a hodd _) (tower_odd a hodd _)
  set t := tower a h
  set s := tower a (h + 1)
  have hs : tower a (h + 1 + 1) = a ^ t * a ^ (s - t) := by
    rw [← pow_add, Nat.add_sub_cancel' hlt.le]; rfl
  have hD : tower a (h + 1 + 1) - s = a ^ t * (a ^ (s - t) - 1) := by
    rw [hs, Nat.mul_sub_one]; rfl
  have hne : s - t ≠ 0 := by omega
  have hpow1 : 1 < a ^ (s - t) := Nat.one_lt_pow hne ha
  have hpt : a ^ t ≠ 0 := by positivity
  have h2 : ¬ 2 ∣ a := by rcases hodd with ⟨k, rfl⟩; omega
  rw [hD]
  constructor
  · rw [padicValNat.mul hpt (by omega), padicValNat.eq_zero_of_not_dvd
      (show ¬ 2 ∣ a ^ t from fun hd => h2 (Nat.prime_two.dvd_of_dvd_pow hd)), zero_add]
    have := padicValNat.pow_two_sub_pow (x := a) (y := 1) ha (by rcases hodd with ⟨k, rfl⟩; omega)
      h2 hne hE
    rw [one_pow] at this; exact this
  · rw [padicValNat.mul hpt (by omega), padicValNat.eq_zero_of_not_dvd
      (show ¬ 5 ∣ a ^ t from fun hd => h5 ((by norm_num : Nat.Prime 5).dvd_of_dvd_pow hd)), zero_add]
    have := padicValNat.pow_sub_pow (p := 5) ⟨2, rfl⟩ (x := a) (y := 1) ha h5' h5 hne
    rw [one_pow] at this; exact this

lemma speed_aux (x y : ℕ → ℕ) (c d : ℕ) (hx : ∀ h, x (h + 1) = x h + c)
    (hy : ∀ h, y (h + 1) = y h + d) :
    ∃ h0, ∀ h, h0 ≤ h → min (x (h + 1)) (y (h + 1)) = min (x h) (y h) + min c d := by
  have cx : ∀ h, x h = x 0 + c * h := by
    intro h; induction h with
    | zero => simp
    | succ k ih => rw [hx, ih]; ring
  have cy : ∀ h, y h = y 0 + d * h := by
    intro h; induction h with
    | zero => simp
    | succ k ih => rw [hy, ih]; ring
  refine ⟨x 0 + y 0, fun h hh => ?_⟩
  rw [hx, hy]
  have e1 := cx h
  have e2 := cy h
  rcases lt_trichotomy c d with hcd | hcd | hcd
  · have : (c + 1) * h ≤ d * h := Nat.mul_le_mul_right h hcd
    rw [add_mul, one_mul] at this
    generalize c * h = P at *
    generalize d * h = Q at *
    omega
  · subst hcd; omega
  · have : (d + 1) * h ≤ c * h := Nat.mul_le_mul_right h hcd
    rw [add_mul, one_mul] at this
    generalize c * h = P at *
    generalize d * h = Q at *
    omega

lemma v2_10 : padicValNat 2 10 = 1 := by
  rw [show (10:ℕ) = 2 * 5 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
    padicValNat.self (by norm_num), padicValNat.eq_zero_of_not_dvd (by norm_num)]

lemma v5_10 : padicValNat 5 10 = 1 := by
  rw [show (10:ℕ) = 2 * 5 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
    padicValNat.self (by norm_num), padicValNat.eq_zero_of_not_dvd (by norm_num)]

lemma vpow (p : ℕ) [Fact p.Prime] (b : ℕ) (hb : b ≠ 0) :
    ∀ n : ℕ, padicValNat p (b ^ n) = n * padicValNat p b
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, padicValNat.mul (by positivity) hb, vpow p b hb n]; ring

lemma part1 (n : ℕ) (hn : 1 ≤ n) :
    HasConstantSpeed ((10 ^ n + 1) ^ n) (n + trailingZeros n) := by
  set B := 10 ^ n + 1 with hBdef
  set a := B ^ n with hadef
  have hn0 : n ≠ 0 := by omega
  have hB1 : 1 < B := by have : 1 ≤ 10 ^ n := Nat.one_le_pow _ _ (by norm_num); omega
  have ha : 1 < a := Nat.one_lt_pow hn0 hB1
  have h5d : 5 ∣ 10 ^ n := dvd_pow (by norm_num) hn0
  have hB5 : B % 5 = 1 := by omega
  have ha5 : a % 5 = 1 := by rw [hadef, Nat.pow_mod, hB5, one_pow]; norm_num
  have h2d : 2 ∣ 10 ^ n := dvd_pow (by norm_num) hn0
  have hB2 : B % 2 = 1 := by omega
  have ha2 : a % 2 = 1 := by rw [hadef, Nat.pow_mod, hB2, one_pow]; norm_num
  have hodd : Odd a := Nat.odd_iff.mpr ha2
  have c5 : padicValNat 5 (a - 1) = n + padicValNat 5 n := by
    have := padicValNat.pow_sub_pow (p := 5) ⟨2, rfl⟩ (x := B) (y := 1) hB1 (by omega) (by omega) hn0
    rw [one_pow] at this
    rw [hadef, this, show B - 1 = 10 ^ n by omega, vpow 5 10 (by norm_num), v5_10, mul_one]
  -- c2 data
  have hc2 : 1 ≤ padicValNat 2 (a + 1) ∧
      padicValNat 2 (a + 1) + padicValNat 2 (a - 1) - 1 = n + padicValNat 2 n ∨
      (n = 1 ∧ padicValNat 2 (a + 1) = 2 ∧ padicValNat 2 (a - 1) = 1) := by
    rcases Nat.lt_or_ge n 2 with h1 | h2
    · right
      have : n = 1 := by omega
      subst this
      refine ⟨rfl, ?_, ?_⟩
      · rw [hadef, hBdef, show (10 ^ 1 + 1) ^ 1 + 1 = 2 ^ 2 * 3 by norm_num,
          padicValNat.mul (by norm_num) (by norm_num), padicValNat.prime_pow,
          padicValNat.eq_zero_of_not_dvd (by norm_num)]
      · rw [hadef, hBdef, show (10 ^ 1 + 1) ^ 1 - 1 = 10 by norm_num, v2_10]
    · left
      have h4 : 4 ∣ 10 ^ n := (show 4 ∣ 10 ^ 2 by norm_num).trans (pow_dvd_pow 10 h2)
      have hB4 : B % 4 = 1 := by omega
      have ha4 : a % 4 = 1 := by rw [hadef, Nat.pow_mod, hB4, one_pow]; norm_num
      have e1 : padicValNat 2 (a + 1) = 1 := v2_of_mod4 _ (by omega)
      have e2 : padicValNat 2 (a - 1) = n + padicValNat 2 n := by
        rw [hadef, L2 B n hB1 hB4 hn0, show B - 1 = 10 ^ n by omega,
          vpow 2 10 (by norm_num), v2_10, mul_one]
      omega
  have hP : 1 ≤ padicValNat 2 (a + 1) := by rcases hc2 with h | h <;> omega
  have hmin : min (padicValNat 2 (a + 1) + padicValNat 2 (a - 1) - 1) (padicValNat 5 (a - 1))
      = n + trailingZeros n := by
    unfold trailingZeros
    rw [Nat.factorization_def _ Nat.prime_two, Nat.factorization_def _ (by norm_num : Nat.Prime 5)]
    rcases hc2 with h | ⟨rfl, h1, h2⟩
    · rw [h.2, c5]; omega
    · rw [h1, h2, c5]; simp
  obtain ⟨h0, H⟩ := speed_aux (fun h => padicValNat 2 (tower a (h + 1) - tower a h))
    (fun h => padicValNat 5 (tower a (h + 1) - tower a h))
    (padicValNat 2 (a + 1) + padicValNat 2 (a - 1) - 1) (padicValNat 5 (a - 1))
    (fun h => by
      have := (step a ha hodd (by omega) (by omega) h).1
      show _ = _ + _
      omega)
    (fun h => by
      have := (step a ha hodd (by omega) (by omega) h).2
      show _ = _ + _
      omega)
  refine ⟨h0, fun h hh => ?_⟩
  rw [agree_eq, agree_eq, ← hmin]
  exact H h hh

lemma not_pow (n : ℕ) (hn : 1 ≤ n) (c p : ℕ) (hp : p.Prime) : 10 ^ n + 1 ≠ c ^ p := by
  intro hc
  rcases Nat.lt_or_ge n 2 with h1 | h2
  · have : n = 1 := by omega
    subst this
    have h11 : Nat.Prime 11 := by norm_num
    have := (Nat.Prime.pow_eq_iff h11).1 (by rw [← hc]; norm_num)
    have := hp.one_lt
    omega
  · have hc2 : 2 ≤ c := by
      rcases Nat.lt_or_ge c 2 with h | h
      · interval_cases c
        · rw [zero_pow hp.ne_zero] at hc; simp at hc
        · rw [one_pow] at hc; simp at hc
      · exact h
    have h5d : 5 ∣ 10 ^ n := dvd_pow (by norm_num) (by omega)
    rcases hp.eq_two_or_odd' with rfl | hodd
    · obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
      have key : d * (d + 2) = 10 ^ n := by
        have : (d + 1) ^ 2 = d * (d + 2) + 1 := by ring
        omega
      have h5n : 5 ^ n ∣ d * (d + 2) := key ▸ pow_dvd_pow_of_dvd (by norm_num) n
      have hF : 5 ^ n ≤ d + 2 := by
        by_cases h5 : 5 ∣ d
        · have hnd : ¬ 5 ∣ d + 2 := by omega
          have cop : Nat.Coprime (5 ^ n) (d + 2) :=
            Nat.Coprime.pow_left n ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 hnd)
          have := Nat.le_of_dvd (by omega) (cop.dvd_of_dvd_mul_right h5n)
          omega
        · have cop : Nat.Coprime (5 ^ n) d :=
            Nat.Coprime.pow_left n ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 h5)
          exact Nat.le_of_dvd (by omega) (cop.dvd_of_dvd_mul_left h5n)
      have hG : 4 ≤ 2 ^ n := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) h2
      have hGG : 2 ^ n * 2 ^ n ≤ 5 ^ n := by
        rw [← mul_pow]; exact Nat.pow_le_pow_left (by norm_num) n
      have h10 : 10 ^ n = 2 ^ n * 5 ^ n := by rw [← mul_pow]; norm_num
      rw [h10] at key
      generalize 2 ^ n = G at *
      generalize 5 ^ n = F at *
      have k1 : d * F ≤ d * (d + 2) := Nat.mul_le_mul_left d hF
      have k2 : F * F ≤ (d + 2) * F := Nat.mul_le_mul_right F hF
      have k3 : F * F ≤ (G + 2) * F := by nlinarith
      have hF0 : 0 < F := by nlinarith
      have k4 : F ≤ G + 2 := Nat.le_of_mul_le_mul_right k3 hF0
      nlinarith
    · have hp3 : 3 ≤ p := by have := hp.two_le; rcases hodd with ⟨t, rfl⟩; omega
      by_cases h5 : 5 ∣ c - 1
      · have hx : ¬ 5 ∣ c := by omega
        have := padicValNat.pow_sub_pow (p := 5) ⟨2, rfl⟩ (x := c) (y := 1) (by omega) h5 hx
          hp.ne_zero
        rw [one_pow, ← hc, show 10 ^ n + 1 - 1 = 10 ^ n by omega,
          vpow 5 10 (by norm_num), v5_10, mul_one] at this
        have hvp : padicValNat 5 p ≤ 1 := by
          by_cases hd : 5 ∣ p
          · have : p = 5 := ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).1 hd).symm
            subst this; rw [padicValNat.self (by norm_num)]
          · rw [padicValNat.eq_zero_of_not_dvd hd]; omega
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
        have hdv : 5 ^ (k + 1) ∣ c - 1 := (padicValNat_dvd_iff_le (by omega)).2 (by omega)
        have hF := Nat.le_of_dvd (by omega) hdv
        have h3 : c ^ 3 ≤ c ^ p := Nat.pow_le_pow_right (by omega) hp3
        have h4 : (5 ^ (k + 1) + 1) ^ 3 ≤ c ^ 3 := Nat.pow_le_pow_left (by omega) 3
        have h5' : (5 ^ (k + 1)) ^ 3 < (5 ^ (k + 1) + 1) ^ 3 :=
          Nat.pow_lt_pow_left (by omega) (by norm_num)
        have h6 : (5 ^ (k + 1)) ^ 3 = 125 * 125 ^ k := by
          rw [show (125:ℕ) = 5 ^ 3 by norm_num, ← pow_mul, ← pow_mul, ← pow_add]
          congr 1; ring
        have h7 : 10 ^ k ≤ 125 ^ k := Nat.pow_le_pow_left (by norm_num) k
        have h8 : 10 ^ (k + 2) = 100 * 10 ^ k := by ring
        have h9 : 1 ≤ 10 ^ k := Nat.one_le_pow _ _ (by norm_num)
        rw [h8] at hc
        generalize 10 ^ k = t at *
        generalize 125 ^ k = w at *
        generalize (5 ^ (k + 1)) ^ 3 = F3 at *
        omega
      · have hmod : c ^ p % 5 = 1 := by rw [← hc]; omega
        have hr1 : c % 5 ≠ 1 := by omega
        have e : c ^ p = (c ^ 4) ^ (p / 4) * c ^ (p % 4) := by
          rw [← pow_mul, ← pow_add, Nat.div_add_mod]
        have hs : p % 4 = 1 ∨ p % 4 = 3 := by rcases hodd with ⟨t, rfl⟩; omega
        generalize hr : c % 5 = r at hr1
        have h4 : c ^ 4 % 5 = r ^ 4 % 5 := by rw [Nat.pow_mod, hr]
        have hs' : c ^ (p % 4) % 5 = r ^ (p % 4) % 5 := by rw [Nat.pow_mod, hr]
        have hall : c ^ p % 5 = ((r ^ 4 % 5) ^ (p / 4) % 5) * (r ^ (p % 4) % 5) % 5 := by
          rw [e, Nat.mul_mod, Nat.pow_mod, h4, hs']
        have hr5 : r < 5 := by omega
        rw [hall] at hmod
        generalize p / 4 = q at hmod
        rcases hs with hs | hs <;> rw [hs] at hmod <;> interval_cases r <;> simp at hmod <;> omega

lemma root (B m n k : ℕ) (hB : 0 < B) (hn : 1 ≤ n) (hk : n < k) (h : B ^ n = m ^ k) :
    ∃ c j, 2 ≤ j ∧ B = c ^ j := by
  have hg : 0 < Nat.gcd n k := Nat.gcd_pos_of_pos_left _ (by omega)
  set g := Nat.gcd n k with hgdef
  have hn' : n = n / g * g := (Nat.div_mul_cancel (Nat.gcd_dvd_left n k)).symm
  have hk' : k = k / g * g := (Nat.div_mul_cancel (Nat.gcd_dvd_right n k)).symm
  have cop : Nat.Coprime (n / g) (k / g) := Nat.coprime_div_gcd_div_gcd hg
  set n' := n / g
  set k' := k / g
  have h' : B ^ n' = m ^ k' := by
    apply Nat.pow_left_injective (n := g) (by omega)
    simp only
    rw [← pow_mul, ← pow_mul, ← hn', ← hk']; exact h
  have hn1 : 1 ≤ n' := by
    rcases Nat.eq_zero_or_pos n' with h0 | h0
    · rw [h0, zero_mul] at hn'; omega
    · exact h0
  have hlt : n' < k' := by
    rw [hn', hk'] at hk; exact Nat.lt_of_mul_lt_mul_right hk
  have hk2 : 1 < k' := by omega
  obtain ⟨u, hu⟩ : ∃ u, n' * u % k' = 1 := by
    first
    | exact Nat.exists_mul_mod_eq_one_of_coprime cop hk2
    | exact Nat.exists_mul_emod_eq_one_of_coprime cop hk2
    | (haveI : NeZero k' := ⟨by omega⟩
       refine ⟨((n' : ZMod k')⁻¹).val, ?_⟩
       have h1 := ZMod.coe_mul_inv_eq_one n' cop
       have h2 : ((n' * ((n' : ZMod k')⁻¹).val : ℕ) : ZMod k') = ((1 : ℕ) : ZMod k') := by
         push_cast; rw [ZMod.natCast_zmod_val]; exact h1
       rw [ZMod.natCast_eq_natCast_iff'] at h2
       rw [h2]; exact Nat.mod_eq_of_lt hk2)
  have hnu : n' * u = k' * (n' * u / k') + 1 := by
    have := Nat.div_add_mod (n' * u) k'; omega
  set v := n' * u / k'
  have e1 : (B ^ v) ^ k' * B = (m ^ u) ^ k' := by
    calc (B ^ v) ^ k' * B = B ^ (k' * v + 1) := by rw [← pow_mul, ← pow_succ, mul_comm v k']
      _ = B ^ (n' * u) := by rw [← hnu]
      _ = (B ^ n') ^ u := by rw [pow_mul]
      _ = (m ^ k') ^ u := by rw [h']
      _ = (m ^ u) ^ k' := by rw [← pow_mul, ← pow_mul, mul_comm]
  have hd : B ^ v ∣ m ^ u := (Nat.pow_dvd_pow_iff (by omega)).1 (Dvd.intro _ e1)
  obtain ⟨c, hc⟩ := hd
  rw [hc, mul_pow] at e1
  have hpos : 0 < (B ^ v) ^ k' := by positivity
  exact ⟨c, k', hk2, Nat.eq_of_mul_eq_mul_left hpos e1⟩

end OMA.A381015P

open OMA.S_oeis_a381015 OMA.A381015P in
theorem OMA.solution : type_of% @OMA.S_oeis_a381015.main := by
  intro n hn
  refine ⟨part1 n hn, fun h10 => ⟨⟨⟨10 ^ n + 1, rfl⟩, ?_⟩, ?_⟩⟩
  · rintro k ⟨m, hm⟩
    by_contra hlt
    push_neg at hlt
    obtain ⟨c, j, hj, hc⟩ := root (10 ^ n + 1) m n k (by positivity) hn hlt hm
    obtain ⟨p, hp, r, rfl⟩ := Nat.exists_prime_and_dvd (show j ≠ 1 by omega)
    rw [pow_mul'] at hc
    exact not_pow n hn _ p hp hc
  · have htz : trailingZeros n = 0 := by
      unfold trailingZeros
      rw [Nat.factorization_def _ Nat.prime_two, Nat.factorization_def _ (by norm_num : Nat.Prime 5)]
      by_contra hne
      have a2 : 2 ∣ n := dvd_of_one_le_padicValNat (by omega)
      have a5 : 5 ∣ n := dvd_of_one_le_padicValNat (by omega)
      omega
    have := part1 n hn
    rwa [htz, add_zero] at this
