import OMAStatements.S_oeis_a331786
import Mathlib

namespace OMA.S_oeis_a331786.Proof

private lemma digitSum_zero : digitSum 0 = 0 := by
  simp [digitSum]

private lemma digitSum_eq_add_div (k : ℕ) : digitSum k = k % 10 + digitSum (k / 10) := by
  by_cases hk : k = 0
  · subst hk; simp [digitSum]
  · unfold digitSum
    rw [Nat.digits_def' (by decide : 2 ≤ 10) (Nat.pos_of_ne_zero hk), List.sum_cons]

private lemma digitSum_of_lt_ten {k : ℕ} (hk : k < 10) : digitSum k = k := by
  rw [digitSum_eq_add_div, Nat.mod_eq_of_lt hk, Nat.div_eq_of_lt hk, digitSum_zero, add_zero]

private lemma digitSum_mul_pow_add (x : ℕ) :
    ∀ s r : ℕ, r < 10 ^ s → digitSum (x * 10 ^ s + r) = digitSum x + digitSum r
  | 0, r, hr => by
    have hr0 : r = 0 := by omega
    subst hr0; simp [digitSum_zero]
  | s + 1, r, hr => by
    have h1 : x * 10 ^ (s + 1) + r = (x * 10 ^ s + r / 10) * 10 + r % 10 := by
      rw [pow_succ, ← mul_assoc]; omega
    have hmod : (x * 10 ^ (s + 1) + r) % 10 = r % 10 := by omega
    have hdiv : (x * 10 ^ (s + 1) + r) / 10 = x * 10 ^ s + r / 10 := by omega
    have hr' : r / 10 < 10 ^ s := by
      have : 10 ^ (s + 1) = 10 ^ s * 10 := pow_succ 10 s
      omega
    rw [digitSum_eq_add_div (x * 10 ^ (s + 1) + r), hmod, hdiv,
      digitSum_mul_pow_add x s (r / 10) hr', digitSum_eq_add_div r]
    omega

private lemma digitSum_succ_of_mod_lt {k : ℕ} (h : k % 10 < 9) :
    digitSum (k + 1) = digitSum k + 1 := by
  rw [digitSum_eq_add_div (k + 1), digitSum_eq_add_div k]
  have hm : (k + 1) % 10 = k % 10 + 1 := by omega
  have hd : (k + 1) / 10 = k / 10 := by omega
  rw [hm, hd]; omega

private lemma digitSum_add_of_no_carry (v : ℕ) :
    ∀ k : ℕ, v % 10 + k < 10 → digitSum (v + k) = digitSum v + k
  | 0, _ => by simp
  | k + 1, hk => by
    have hmod : (v + k) % 10 < 9 := by omega
    rw [← add_assoc, digitSum_succ_of_mod_lt hmod, digitSum_add_of_no_carry v k (by omega)]
    omega

private lemma digitSum_mod_nine : ∀ k : ℕ, digitSum k % 9 = k % 9 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k = 0
    · subst hk; simp [digitSum_zero]
    · rw [digitSum_eq_add_div k]
      have hlt : k / 10 < k := Nat.div_lt_self (Nat.pos_of_ne_zero hk) (by decide)
      have hih := ih (k / 10) hlt
      omega

private lemma digitSum_pow_sub_one : ∀ w : ℕ, digitSum (10 ^ w - 1) = 9 * w
  | 0 => by simp [digitSum_zero]
  | w + 1 => by
    have hpow : 1 ≤ 10 ^ w := Nat.one_le_pow _ _ (by decide)
    have heq : 10 ^ (w + 1) - 1 = (10 ^ w - 1) * 10 + 9 := by
      rw [pow_succ]; omega
    rw [heq, digitSum_eq_add_div]
    have hm : ((10 ^ w - 1) * 10 + 9) % 10 = 9 := by omega
    have hd : ((10 ^ w - 1) * 10 + 9) / 10 = 10 ^ w - 1 := by omega
    rw [hm, hd, digitSum_pow_sub_one w]
    omega

private lemma digitSum_pow_sub_one_sub {w d : ℕ} (hw : 1 ≤ w) (hd : d ≤ 9) :
    digitSum (10 ^ w - 1 - d) = 9 * w - d := by
  have hpow : 1 ≤ 10 ^ (w - 1) := Nat.one_le_pow _ _ (by decide)
  have hw1 : 10 ^ w = 10 ^ (w - 1) * 10 := by
    conv_lhs => rw [show w = (w - 1) + 1 by omega, pow_succ]
  have heq : 10 ^ w - 1 - d = (10 ^ (w - 1) - 1) * 10 + (9 - d) := by omega
  rw [heq, digitSum_eq_add_div]
  have hm : ((10 ^ (w - 1) - 1) * 10 + (9 - d)) % 10 = 9 - d := by omega
  have hdiv : ((10 ^ (w - 1) - 1) * 10 + (9 - d)) / 10 = 10 ^ (w - 1) - 1 := by omega
  rw [hm, hdiv, digitSum_pow_sub_one (w - 1)]
  omega

private lemma digitSum_pow_add {w j : ℕ} (hw : 1 ≤ w) (hj : j < 10) :
    digitSum (10 ^ w + j) = 1 + j := by
  have hlt : j < 10 ^ w := by
    have : 10 ^ 1 ≤ 10 ^ w := Nat.pow_le_pow_right (by decide) hw
    omega
  have h1 : 10 ^ w + j = 1 * 10 ^ w + j := by ring
  rw [h1, digitSum_mul_pow_add 1 w j hlt, digitSum_of_lt_ten (by decide), digitSum_of_lt_ten hj]

private lemma digitSum_le_nine_mul : ∀ s r : ℕ, r < 10 ^ s → digitSum r ≤ 9 * s
  | 0, r, hr => by
    have hr0 : r = 0 := by omega
    subst hr0; simp [digitSum_zero]
  | s + 1, r, hr => by
    have hpow : 10 ^ (s + 1) = 10 ^ s * 10 := pow_succ 10 s
    have hr' : r / 10 < 10 ^ s := by omega
    rw [digitSum_eq_add_div r]
    have hih := digitSum_le_nine_mul s (r / 10) hr'
    omega

private lemma digitSum_lt_nine_mul : ∀ s r : ℕ, r < 10 ^ s - 1 → digitSum r < 9 * s
  | 0, r, hr => by omega
  | s + 1, r, hr => by
    have hpow : 10 ^ (s + 1) = 10 ^ s * 10 := pow_succ 10 s
    have hpow1 : 1 ≤ 10 ^ s := Nat.one_le_pow _ _ (by decide)
    rw [digitSum_eq_add_div r]
    by_cases hmod : r % 10 < 9
    · have hr' : r / 10 < 10 ^ s := by omega
      have hle := digitSum_le_nine_mul s (r / 10) hr'
      omega
    · have hr' : r / 10 < 10 ^ s - 1 := by omega
      have hlt := digitSum_lt_nine_mul s (r / 10) hr'
      omega

private lemma digitSum_pos_of_pos : ∀ r : ℕ, 0 < r → 0 < digitSum r := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro hr
    rw [digitSum_eq_add_div r]
    by_cases hm : 0 < r % 10
    · omega
    · have hdiv_pos : 0 < r / 10 := by omega
      have hdiv_lt : r / 10 < r := Nat.div_lt_self hr (by decide)
      have := ih (r / 10) hdiv_lt hdiv_pos
      omega

private lemma exists_digitSum_eq : ∀ s d : ℕ, d ≤ 9 * s → ∃ r < 10 ^ s, digitSum r = d
  | 0, d, hd => ⟨0, by norm_num, by rw [digitSum_zero]; omega⟩
  | s + 1, d, hd => by
    set u := min d 9
    have hu9 : u ≤ 9 := min_le_right d 9
    have hud : u ≤ d := min_le_left d 9
    have hd' : d - u ≤ 9 * s := by omega
    rcases exists_digitSum_eq s (d - u) hd' with ⟨q, hq, hqd⟩
    refine ⟨q * 10 + u, ?_, ?_⟩
    · rw [pow_succ]; omega
    · rw [digitSum_eq_add_div]
      have hm : (q * 10 + u) % 10 = u := by omega
      have hdiv : (q * 10 + u) / 10 = q := by omega
      rw [hm, hdiv, hqd]; omega

/-- Closed-form formula for OEIS A331786 (`n ≥ 1`). -/
private def formula (n : ℕ) : ℕ :=
  let s := (n - 1) / 9
  let t := (n - 1) % 9 + 1
  10 ^ s * (2 * t - Nat.gcd t 9 + 1) - 2

private lemma gcd_nine_eq (n : ℕ) (hn : 1 ≤ n) :
    Nat.gcd ((n - 1) % 9 + 1) 9 = Nat.gcd 9 n := by
  set s := (n - 1) / 9
  set t := (n - 1) % 9 + 1
  have hnt : n = t + s * 9 := by omega
  rw [hnt, Nat.gcd_comm 9 (t + s * 9), Nat.gcd_add_mul_right_left]

private lemma upper_bound (n : ℕ) (hn : 1 ≤ n) :
    ∀ m : ℕ, hasAvoidRun n m → m ≤ formula n := by
  set s := (n - 1) / 9
  set t := (n - 1) % 9 + 1
  set g := Nat.gcd t 9
  set K := 2 * t - g + 1
  have ht1 : 1 ≤ t := by omega
  have ht9 : t ≤ 9 := by omega
  have hnt : n = 9 * s + t := by omega
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_right t (by decide)
  have hg_le_t : g ≤ t := Nat.gcd_le_left 9 (by omega)
  have hg_dvd_t : g ∣ t := Nat.gcd_dvd_left t 9
  have hg_dvd_9 : g ∣ 9 := Nat.gcd_dvd_right t 9
  have hg_dvd_n : g ∣ n := by
    rw [hnt]; exact dvd_add (dvd_mul_of_dvd_left hg_dvd_9 s) hg_dvd_t
  have hK_ge2 : 2 ≤ K := by omega
  have hpow_pos : 1 ≤ 10 ^ s := Nat.one_le_pow _ _ (by decide)
  have hform : formula n = 10 ^ s * K - 2 := rfl
  intro m ⟨N, hN⟩
  by_contra hgt
  push Not at hgt
  rw [hform] at hgt
  -- So N, ..., N + 10^s * K - 2 all have digitSum not divisible by n
  set v := if N % 10 ^ s = 0 then N / 10 ^ s else N / 10 ^ s + 1
  have hv_lo : N ≤ v * 10 ^ s := by
    have hdm := Nat.div_add_mod N (10 ^ s)
    rw [mul_comm] at hdm
    have hlt := Nat.mod_lt N (by omega : 0 < 10 ^ s)
    dsimp only [v]; split_ifs with h
    · omega
    · rw [Nat.add_mul, one_mul]; omega
  have hv_hi : v * 10 ^ s ≤ N + 10 ^ s - 1 := by
    have hdm := Nat.div_add_mod N (10 ^ s)
    rw [mul_comm] at hdm
    dsimp only [v]; split_ifs with h
    · omega
    · rw [Nat.add_mul, one_mul]; omega
  -- Every block j < K - 1 = 2 * t - g satisfies 1 ≤ digitSum (v + j) % n ≤ t - 1
  have hgood : ∀ j < 2 * t - g, 1 ≤ digitSum (v + j) % n ∧ digitSum (v + j) % n ≤ t - 1 := by
    intro j hj
    have hblock : ∀ r < 10 ^ s, ¬ (n ∣ digitSum (v + j) + digitSum r) := by
      intro r hr
      have hidx_lo : N ≤ (v + j) * 10 ^ s + r := by
        rw [Nat.add_mul]; omega
      have hidx_hi : (v + j) * 10 ^ s + r < N + m := by
        have hj1 : j + 1 ≤ K - 1 := by omega
        have h1 : (v + j) * 10 ^ s + r < (v + (K - 1)) * 10 ^ s := by
          have : (j + 1) * 10 ^ s ≤ (K - 1) * 10 ^ s := Nat.mul_le_mul_right _ hj1
          linarith
        have h2 : (v + (K - 1)) * 10 ^ s = v * 10 ^ s + (K - 1) * 10 ^ s := Nat.add_mul _ _ _
        have h3 : (K - 1) * 10 ^ s + 10 ^ s = 10 ^ s * K := by
          have : (K - 1 + 1) * 10 ^ s = 10 ^ s * K := by
            rw [show K - 1 + 1 = K by omega, mul_comm]
          linarith
        omega
      have hnd := hN ((v + j) * 10 ^ s + r - N) (by omega)
      rw [show N + ((v + j) * 10 ^ s + r - N) = (v + j) * 10 ^ s + r by omega,
        digitSum_mul_pow_add (v + j) s r hr] at hnd
      exact hnd
    set c := digitSum (v + j) % n
    have hc_lt : c < n := Nat.mod_lt _ (by omega)
    have hc_ne0 : c ≠ 0 := by
      intro hc0
      have hdvd : n ∣ digitSum (v + j) := Nat.dvd_of_mod_eq_zero hc0
      have := hblock 0 (by omega)
      rw [digitSum_zero, add_zero] at this
      exact this hdvd
    have hc_le : c ≤ t - 1 := by
      by_contra hct
      have hd_le : n - c ≤ 9 * s := by omega
      rcases exists_digitSum_eq s (n - c) hd_le with ⟨r, hr, hdr⟩
      apply hblock r hr
      rw [hdr]
      have hmod : (digitSum (v + j) + (n - c)) % n = 0 := by
        have := Nat.div_add_mod (digitSum (v + j)) n
        have : digitSum (v + j) + (n - c) = n * (digitSum (v + j) / n + 1) := by
          rw [Nat.mul_add, mul_one]; omega
        rw [this]; exact Nat.mul_mod_right n _
      exact Nat.dvd_of_mod_eq_zero hmod
    exact ⟨by omega, hc_le⟩
  -- If t = 1, hgood 0 is immediately absurd
  by_cases ht_eq1 : t = 1
  · have := hgood 0 (by omega)
    omega
  -- Now 2 ≤ t ≤ 9
  set j0 := 9 - v % 10
  by_cases hcarry : j0 < 2 * t - g - 1
  · -- Carry occurs between v + j0 and v + j0 + 1
    have hno1 : ∀ k ≤ j0, digitSum (v + k) = digitSum v + k := by
      intro k hk
      exact digitSum_add_of_no_carry v k (by omega)
    have h0 := hgood 0 (by omega)
    simp only [add_zero] at h0
    set u0 := digitSum v % n
    -- Must have j0 < t - u0, otherwise k = t - u0 <= j0 gives digitSum (v + k) % n = t % n
    have hj0_lt : j0 < t - u0 := by
      by_contra hge
      have hk_le : t - u0 ≤ j0 := by omega
      have hgk := hgood (t - u0) (by omega)
      rw [hno1 (t - u0) hk_le] at hgk
      have hmod_t : (digitSum v + (t - u0)) % n = t % n := by
        rw [Nat.add_mod, show u0 = digitSum v % n from rfl,
          Nat.mod_eq_of_lt (by omega : t - u0 < n),
          show digitSum v % n + (t - digitSum v % n) = t by omega]
      rw [hmod_t] at hgk
      by_cases htn : t < n
      · rw [Nat.mod_eq_of_lt htn] at hgk; omega
      · have hteq : t = n := by omega
        rw [hteq, Nat.mod_self] at hgk; omega
    set u := digitSum (v + j0) % n
    have hu_eq : u = u0 + j0 := by
      dsimp only [u]; rw [hno1 j0 le_rfl]
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : j0 < n), Nat.mod_eq_of_lt (by omega)]
    have hu_ge : j0 + 1 ≤ u := by omega
    have hu_le : u ≤ t - 1 := (hgood j0 (by omega)).2
    -- After the carry, (v + j0 + 1) % 10 = 0
    have hmod0 : (v + j0 + 1) % 10 = 0 := by omega
    have hpost := hgood (j0 + 1) (by omega)
    set u' := digitSum (v + (j0 + 1)) % n
    have hu'_ge : 1 ≤ u' := hpost.1
    have hu'_le : u' ≤ t - 1 := hpost.2
    -- If j0 + 1 + (t - u') < 2 * t - g, then at k = t - u' <= t - 1 <= 8, no second carry!
    have hbound : 2 * t - g ≤ j0 + 1 + (t - u') := by
      by_contra hlt
      have hk_lt10 : (v + (j0 + 1)) % 10 + (t - u') < 10 := by omega
      have hgk := hgood (j0 + 1 + (t - u')) (by omega)
      rw [show v + (j0 + 1 + (t - u')) = (v + (j0 + 1)) + (t - u') by omega,
        digitSum_add_of_no_carry (v + (j0 + 1)) (t - u') hk_lt10] at hgk
      have hmod_t : (digitSum (v + (j0 + 1)) + (t - u')) % n = t % n := by
        rw [Nat.add_mod, show u' = digitSum (v + (j0 + 1)) % n from rfl,
          Nat.mod_eq_of_lt (by omega : t - u' < n),
          show digitSum (v + (j0 + 1)) % n + (t - digitSum (v + (j0 + 1)) % n) = t by omega]
      rw [hmod_t] at hgk
      by_cases htn : t < n
      · rw [Nat.mod_eq_of_lt htn] at hgk; omega
      · have hteq : t = n := by omega
        rw [hteq, Nat.mod_self] at hgk; omega
    -- Now t - g + 1 <= u + 1 - u' <= t - 1, yet g | (u + 1 - u')
    have hdiff_lo : t - g + 1 ≤ u + 1 - u' := by omega
    have hdiff_hi : u + 1 - u' ≤ t - 1 := by omega
    have hmod_g : (u + 1) % g = u' % g := by
      have hd_g : ∀ k, digitSum k % g = k % g := fun k => by
        rw [← Nat.mod_mod_of_dvd (digitSum k) hg_dvd_9, digitSum_mod_nine,
            Nat.mod_mod_of_dvd k hg_dvd_9]
      have hu_g : u % g = (v + j0) % g := by
        dsimp only [u]; rw [Nat.mod_mod_of_dvd _ hg_dvd_n, hd_g]
      have hu'_g : u' % g = (v + (j0 + 1)) % g := by
        dsimp only [u']; rw [Nat.mod_mod_of_dvd _ hg_dvd_n, hd_g]
      rw [hu'_g, show v + (j0 + 1) = (v + j0) + 1 by omega, Nat.add_mod, Nat.add_mod (v + j0), hu_g]
    have hdvd_diff : g ∣ (u + 1 - u') := by
      have hle : u' ≤ u + 1 := by omega
      have hmod0 : (u + 1 - u') % g = 0 := by
        have h1 := Nat.div_add_mod (u + 1) g
        have h2 := Nat.div_add_mod u' g
        have heq : u + 1 - u' = g * ((u + 1) / g - u' / g) := by
          rw [Nat.mul_sub_left_distrib]; omega
        rw [heq]; exact Nat.mul_mod_right g _
      exact Nat.dvd_of_mod_eq_zero hmod0
    rcases hg_dvd_t with ⟨a, ha⟩
    rcases hdvd_diff with ⟨b, hb⟩
    have h1 : g * (a - 1) < g * b := by
      rw [Nat.mul_sub_left_distrib, mul_one]; omega
    have h2 : g * b < g * a := by omega
    have hlt1 : a - 1 < b := lt_of_mul_lt_mul_left h1 (Nat.zero_le g)
    have hlt2 : b < a := lt_of_mul_lt_mul_left h2 (Nat.zero_le g)
    omega
  · -- No carry in the entire run 0 .. 2*t - g - 1
    have h0 := hgood 0 (by omega)
    simp only [add_zero] at h0
    set u0 := digitSum v % n
    have hk_lt : t - u0 < 2 * t - g := by omega
    have hk_nc : v % 10 + (t - u0) < 10 := by omega
    have hgk := hgood (t - u0) hk_lt
    rw [digitSum_add_of_no_carry v (t - u0) hk_nc] at hgk
    have hmod_t : (digitSum v + (t - u0)) % n = t % n := by
      rw [Nat.add_mod, show u0 = digitSum v % n from rfl,
        Nat.mod_eq_of_lt (by omega : t - u0 < n),
        show digitSum v % n + (t - digitSum v % n) = t by omega]
    rw [hmod_t] at hgk
    by_cases htn : t < n
    · rw [Nat.mod_eq_of_lt htn] at hgk; omega
    · have hteq : t = n := by omega
      rw [hteq, Nat.mod_self] at hgk; omega

private lemma exists_w_congr (n : ℕ) (hn : 2 ≤ n) :
    let t := (n - 1) % 9 + 1
    let g := Nat.gcd t 9
    ∃ w : ℕ, 2 ≤ w ∧ n ∣ (9 * w - (t - g)) ∧ t - g ≤ 9 * w := by
  intro t g
  have ht1 : 1 ≤ t := by omega
  have ht9 : t ≤ 9 := by omega
  have hg_le : g ≤ t := Nat.gcd_le_left 9 (by omega)
  have hg_dvd_t : g ∣ t := Nat.gcd_dvd_left t 9
  have hg_eq : Nat.gcd 9 n = g := (gcd_nine_eq n (by omega)).symm
  rcases hg_dvd_t with ⟨k, hk⟩
  have hk_pos : 1 ≤ k := by
    by_contra h0; have : k = 0 := by omega
    rw [this, mul_zero] at hk; omega
  have hbez : (g : ℤ) = (9 : ℤ) * Nat.gcdA 9 n + (n : ℤ) * Nat.gcdB 9 n := by
    have := Nat.gcd_eq_gcd_ab 9 n
    rw [hg_eq] at this; exact this
  set c : ℤ := Nat.gcdA 9 n * ((k - 1 : ℕ) : ℤ)
  set d : ℤ := Nat.gcdB 9 n * ((k - 1 : ℕ) : ℤ)
  have hlin : (9 : ℤ) * c + (n : ℤ) * d = ((t - g : ℕ) : ℤ) := by
    have htg : ((t - g : ℕ) : ℤ) = (g : ℤ) * ((k - 1 : ℕ) : ℤ) := by
      zify [hg_le, hk_pos]; rw [hk]; push_cast; ring
    rw [htg, hbez]; ring
  set r : ℤ := c % (n : ℤ)
  have hr_nonneg : 0 ≤ r := Int.emod_nonneg c (by omega)
  have hr_lt : r < (n : ℤ) := Int.emod_lt_of_pos c (by omega)
  set w : ℕ := r.toNat + 2 * n
  refine ⟨w, by omega, ?_, by omega⟩
  have hw_cast : (w : ℤ) = r + 2 * (n : ℤ) := by
    dsimp only [w]; omega
  have hdiv_z : ((n : ℤ) ∣ (9 * (w : ℤ) - ((t - g : ℕ) : ℤ))) := by
    have hq : r + (n : ℤ) * (c / (n : ℤ)) = c := Int.emod_add_mul_ediv c (n : ℤ)
    refine ⟨18 - 9 * (c / (n : ℤ)) - d, ?_⟩
    rw [hw_cast]
    linarith
  have hsub_cast : ((9 * w - (t - g) : ℕ) : ℤ) = 9 * (w : ℤ) - ((t - g : ℕ) : ℤ) := by
    zify [show t - g ≤ 9 * w by omega]
  rw [← hsub_cast] at hdiv_z
  exact Int.ofNat_dvd.mp hdiv_z

private lemma lower_bound (n : ℕ) (hn : 1 ≤ n) : hasAvoidRun n (formula n) := by
  by_cases hn1 : n = 1
  · subst hn1
    have hf : formula 1 = 0 := by decide
    rw [hf]
    exact ⟨0, fun i hi => by omega⟩
  have hn2 : 2 ≤ n := by omega
  set s := (n - 1) / 9
  set t := (n - 1) % 9 + 1
  set g := Nat.gcd t 9
  set K := 2 * t - g + 1
  have ht1 : 1 ≤ t := by omega
  have ht9 : t ≤ 9 := by omega
  have hnt : n = 9 * s + t := by omega
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_right t (by decide)
  have hg_le_t : g ≤ t := Nat.gcd_le_left 9 (by omega)
  have hpow_s : 1 ≤ 10 ^ s := Nat.one_le_pow _ _ (by decide)
  rcases exists_w_congr n hn2 with ⟨w, hw2, hndvd, h9w_ge⟩
  have hpow_w : 100 ≤ 10 ^ w := by
    have : 10 ^ 2 ≤ 10 ^ w := Nat.pow_le_pow_right (by decide) hw2
    norm_num at this; exact this
  set q := 10 ^ w - (t - g + 1)
  set N := q * 10 ^ s + 1
  refine ⟨N, fun i hi => ?_⟩
  have hform : formula n = 10 ^ s * K - 2 := rfl
  rw [hform] at hi
  set val := N + i
  set x := val / 10 ^ s
  set r := val % 10 ^ s
  have hr_lt : r < 10 ^ s := Nat.mod_lt val (by omega)
  have hval_eq : val = x * 10 ^ s + r := by
    have := Nat.div_add_mod val (10 ^ s)
    rw [mul_comm] at this
    exact this.symm
  have hds_val : digitSum val = digitSum x + digitSum r := by
    rw [hval_eq, digitSum_mul_pow_add x s r hr_lt]
  have hds_r_le : digitSum r ≤ 9 * s := digitSum_le_nine_mul s r hr_lt
  have hx_lo : q ≤ x := by
    have h1 : q * 10 ^ s ≤ val := by omega
    have h2 : q * 10 ^ s ≤ x * 10 ^ s + r := by omega
    by_contra hlt
    have : (x + 1) * 10 ^ s ≤ q * 10 ^ s := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, one_mul] at this; omega
  have hval_hi : val ≤ (10 ^ w + t - 1) * 10 ^ s + (10 ^ s - 1) - 1 := by
    have hq_add : q + (K - 1) = 10 ^ w + t - 1 := by omega
    have h1 : q * 10 ^ s + 10 ^ s * K = (10 ^ w + t - 1) * 10 ^ s + 10 ^ s := by
      have : q * 10 ^ s + (K - 1) * 10 ^ s = (10 ^ w + t - 1) * 10 ^ s := by
        rw [← Nat.add_mul, hq_add]
      have : 10 ^ s * K = (K - 1) * 10 ^ s + 10 ^ s := by
        rw [mul_comm]
        conv_lhs => rw [show K = (K - 1) + 1 by omega]
        rw [Nat.add_mul, one_mul]
      omega
    omega
  have hx_hi : x ≤ 10 ^ w + t - 1 := by
    by_contra hgt
    have : (10 ^ w + t) * 10 ^ s ≤ x * 10 ^ s := Nat.mul_le_mul_right _ (by omega)
    rw [show 10 ^ w + t = (10 ^ w + t - 1) + 1 by omega, Nat.add_mul, one_mul] at this
    omega
  rw [hds_val]
  -- Split into 4 cases on x
  by_cases hx1 : x = q
  · -- Case 1: x = q, 1 ≤ r < 10^s
    have hr_pos : 0 < r := by
      rw [hx1] at hval_eq; omega
    have hds_r_pos : 0 < digitSum r := digitSum_pos_of_pos r hr_pos
    have hds_q : digitSum x = 9 * w - (t - g) := by
      rw [hx1]
      have hq_eq : q = 10 ^ w - 1 - (t - g) := by omega
      rw [hq_eq, digitSum_pow_sub_one_sub (by omega) (by omega)]
    rw [hds_q]
    intro hdvd
    have hmod0 : (9 * w - (t - g) + digitSum r) % n = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have hmod1 : (9 * w - (t - g)) % n = 0 := Nat.mod_eq_zero_of_dvd hndvd
    rw [Nat.add_mod, hmod1, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)] at hmod0
    omega
  · by_cases hx2 : x < 10 ^ w
    · -- Case 2: q < x < 10^w, so x = 10^w - 1 - d with 0 ≤ d ≤ t - g - 1
      set j := x - q
      have hj_lo : 1 ≤ j := by omega
      have hj_hi : j ≤ t - g := by omega
      have hds_x : digitSum x = (9 * w - (t - g)) + j := by
        have hx_eq : x = 10 ^ w - 1 - (t - g - j) := by omega
        rw [hx_eq, digitSum_pow_sub_one_sub (by omega) (by omega)]
        omega
      rw [hds_x]
      intro hdvd
      have hmod0 : ((9 * w - (t - g)) + j + digitSum r) % n = 0 := Nat.mod_eq_zero_of_dvd hdvd
      have hmod1 : (9 * w - (t - g)) % n = 0 := Nat.mod_eq_zero_of_dvd hndvd
      rw [add_assoc, Nat.add_mod, hmod1, zero_add, Nat.mod_mod,
        Nat.mod_eq_of_lt (by omega)] at hmod0
      omega
    · by_cases hx3 : x < 10 ^ w + t - 1
      · -- Case 3: 10^w ≤ x < 10^w + t - 1
        set j := x - 10 ^ w
        have hj_hi : j ≤ t - 2 := by omega
        have hds_x : digitSum x = 1 + j := by
          rw [show x = 10 ^ w + j by omega]
          exact digitSum_pow_add (by omega) (by omega)
        rw [hds_x]
        intro hdvd
        have hmod0 : (1 + j + digitSum r) % n = 0 := Nat.mod_eq_zero_of_dvd hdvd
        rw [Nat.mod_eq_of_lt (by omega)] at hmod0
        omega
      · -- Case 4: x = 10^w + t - 1
        have hx4 : x = 10 ^ w + t - 1 := by omega
        have hr_lt2 : r < 10 ^ s - 1 := by
          rw [hx4] at hval_eq; omega
        have hds_r_lt : digitSum r < 9 * s := digitSum_lt_nine_mul s r hr_lt2
        have hds_x : digitSum x = t := by
          rw [hx4, show 10 ^ w + t - 1 = 10 ^ w + (t - 1) by omega,
            digitSum_pow_add (by omega) (by omega)]
          omega
        rw [hds_x]
        intro hdvd
        have hmod0 : (t + digitSum r) % n = 0 := Nat.mod_eq_zero_of_dvd hdvd
        rw [Nat.mod_eq_of_lt (by omega)] at hmod0
        omega

private lemma a_eq_formula (n : ℕ) (hn : 1 ≤ n) : a n = formula n := by
  unfold a
  rw [if_neg (by omega)]
  exact IsGreatest.csSup_eq ⟨lower_bound n hn, fun m hm => upper_bound n hn m hm⟩

private lemma a_recurrence (n : ℕ) (hn : 10 < n) :
    (a n : ℤ) = (a (n - 1) : ℤ) + 10 * (a (n - 9) : ℤ) - 10 * (a (n - 10) : ℤ) := by
  rw [a_eq_formula n (by omega), a_eq_formula (n - 1) (by omega),
      a_eq_formula (n - 9) (by omega), a_eq_formula (n - 10) (by omega)]
  unfold formula; dsimp only
  have hs1 : (n - 1) / 9 = (n - 9 - 1) / 9 + 1 := by omega
  have ht1 : (n - 1) % 9 = (n - 9 - 1) % 9 := by omega
  have hs2 : (n - 1 - 1) / 9 = (n - 10 - 1) / 9 + 1 := by omega
  have ht2 : (n - 1 - 1) % 9 = (n - 10 - 1) % 9 := by omega
  have hge (k : ℕ) : 2 ≤ 10 ^ ((k - 1) / 9) * (2 * ((k - 1) % 9 + 1) - Nat.gcd ((k - 1) % 9 + 1) 9 + 1) := by
    have h1 : 1 ≤ 10 ^ ((k - 1) / 9) := Nat.one_le_pow _ _ (by decide)
    have h2 : Nat.gcd ((k - 1) % 9 + 1) 9 ≤ (k - 1) % 9 + 1 := Nat.gcd_le_left 9 (by omega)
    have h3 : 2 ≤ 2 * ((k - 1) % 9 + 1) - Nat.gcd ((k - 1) % 9 + 1) 9 + 1 := by omega
    nlinarith
  have hsub (k : ℕ) : Nat.gcd ((k - 1) % 9 + 1) 9 ≤ 2 * ((k - 1) % 9 + 1) := by
    have := Nat.gcd_le_left 9 (show 0 < (k - 1) % 9 + 1 by omega); omega
  have h1 := hge n; have h2 := hge (n - 1); have h3 := hge (n - 9); have h4 := hge (n - 10)
  have s1 := hsub n; have s2 := hsub (n - 1); have s3 := hsub (n - 9); have s4 := hsub (n - 10)
  rw [hs1] at h1 ⊢
  rw [ht1] at h1 s1 ⊢
  rw [hs2] at h2 ⊢
  rw [ht2] at h2 s2 ⊢
  zify [h1, h2, h3, h4, s1, s2, s3, s4]
  rw [pow_succ, pow_succ]
  ring

private lemma a_small (n : ℕ) (hn : n ≤ 10) :
    a n = if n = 0 then 0 else formula n := by
  by_cases h0 : n = 0
  · subst h0; simp [a]
  · rw [if_neg h0]; exact a_eq_formula n (by omega)

private lemma a_gf :
    (1 - PowerSeries.X) * (1 - 10 * PowerSeries.X ^ 9) * PowerSeries.mk (fun n => (a n : ℤ)) =
      2 * PowerSeries.X ^ 2 *
        (1 + 2 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3 + 2 * PowerSeries.X ^ 5 +
          PowerSeries.X ^ 6 - 3 * PowerSeries.X ^ 7 + 5 * PowerSeries.X ^ 8) := by
  set F : PowerSeries ℤ := PowerSeries.mk (fun n => (a n : ℤ))
  have hlhs_rw : (1 - PowerSeries.X) * (1 - 10 * PowerSeries.X ^ 9) * F =
      F - PowerSeries.X * F - 10 * (PowerSeries.X ^ 9 * F) + 10 * (PowerSeries.X ^ 10 * F) := by
    have h10 : (PowerSeries.X : PowerSeries ℤ) * PowerSeries.X ^ 9 = PowerSeries.X ^ 10 := by
      rw [← pow_succ']
    calc (1 - PowerSeries.X) * (1 - 10 * PowerSeries.X ^ 9) * F
        = (1 - PowerSeries.X - 10 * PowerSeries.X ^ 9 + 10 * (PowerSeries.X * PowerSeries.X ^ 9)) * F := by ring
      _ = (1 - PowerSeries.X - 10 * PowerSeries.X ^ 9 + 10 * PowerSeries.X ^ 10) * F := by rw [h10]
      _ = F - PowerSeries.X * F - 10 * (PowerSeries.X ^ 9 * F) + 10 * (PowerSeries.X ^ 10 * F) := by ring
  have hrhs_rw : 2 * PowerSeries.X ^ 2 *
      (1 + 2 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3 + 2 * PowerSeries.X ^ 5 +
        PowerSeries.X ^ 6 - 3 * PowerSeries.X ^ 7 + 5 * PowerSeries.X ^ 8) =
      (2 : ℤ) • (PowerSeries.X : PowerSeries ℤ) ^ 2 +
      (4 : ℤ) • PowerSeries.X ^ 4 +
      (2 : ℤ) • PowerSeries.X ^ 5 +
      (4 : ℤ) • PowerSeries.X ^ 7 +
      (2 : ℤ) • PowerSeries.X ^ 8 -
      (6 : ℤ) • PowerSeries.X ^ 9 +
      (10 : ℤ) • PowerSeries.X ^ 10 := by
    simp only [zsmul_eq_mul, Int.cast_ofNat]
    ring
  rw [hlhs_rw, hrhs_rw]
  ext n
  have hX1 : PowerSeries.coeff n (PowerSeries.X * F) =
      if 1 ≤ n then (a (n - 1) : ℤ) else 0 := by
    have := PowerSeries.coeff_X_pow_mul' F 1 n
    simpa [F, pow_one] using this
  have hX9 : PowerSeries.coeff n (PowerSeries.X ^ 9 * F) =
      if 9 ≤ n then (a (n - 9) : ℤ) else 0 := by
    simpa [F] using PowerSeries.coeff_X_pow_mul' F 9 n
  have hX10 : PowerSeries.coeff n (PowerSeries.X ^ 10 * F) =
      if 10 ≤ n then (a (n - 10) : ℤ) else 0 := by
    simpa [F] using PowerSeries.coeff_X_pow_mul' F 10 n
  have hmul10 : ∀ G : PowerSeries ℤ, PowerSeries.coeff n ((10 : PowerSeries ℤ) * G) =
      10 * PowerSeries.coeff n G := fun G => by
    have : (10 : PowerSeries ℤ) * G = (10 : ℤ) • G := by simp [zsmul_eq_mul]
    rw [this, map_zsmul, zsmul_eq_mul, Int.cast_ofNat]
  simp only [map_add, map_sub, hmul10, hX1, hX9, hX10, map_zsmul]
  simp only [zsmul_eq_mul, PowerSeries.coeff_X_pow, PowerSeries.coeff_mk, F]
  by_cases hn : n ≤ 10
  · interval_cases n <;> simp [a_small, formula]
  · have hgt : 10 < n := by omega
    have hrec := a_recurrence n hgt
    have h1 : 1 ≤ n := by omega
    have h9 : 9 ≤ n := by omega
    have h10 : 10 ≤ n := by omega
    simp only [h1, h9, h10, ↓reduceIte]
    have hne : n ≠ 2 ∧ n ≠ 4 ∧ n ≠ 5 ∧ n ≠ 7 ∧ n ≠ 8 ∧ n ≠ 9 ∧ n ≠ 10 := by omega
    simp only [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2.1,
      hne.2.2.2.2.2.2, ↓reduceIte]
    linarith

private lemma main_proof :
    (∀ n > 10, (a n : ℤ) = (a (n - 1) : ℤ) + 10 * (a (n - 9) : ℤ) - 10 * (a (n - 10) : ℤ)) ∧
    (1 - PowerSeries.X) * (1 - 10 * PowerSeries.X ^ 9) * PowerSeries.mk (fun n => (a n : ℤ)) =
      2 * PowerSeries.X ^ 2 *
        (1 + 2 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3 + 2 * PowerSeries.X ^ 5 +
          PowerSeries.X ^ 6 - 3 * PowerSeries.X ^ 7 + 5 * PowerSeries.X ^ 8) :=
  ⟨a_recurrence, a_gf⟩

end OMA.S_oeis_a331786.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a331786.main :=
  OMA.S_oeis_a331786.Proof.main_proof
