import OMAStatements.S_oeis_a145281
import Mathlib

namespace A145281Aux
open OMA.S_oeis_a145281

lemma poly (p b t d : ℤ) (hb : 2 ≤ b) (hp : 3 ≤ p) (h1 : d + 2*t = p*b)
    (h2 : (t+1)^2 < 2*p*b) (h3 : d*b ≤ p - 3) : False := by
  have hd' : d = p*b - 2*t := by linarith
  subst hd'
  have hX : p*b^2 - p + 3 + 2*b ≤ 2*t*b + 2*b := by nlinarith
  have hY : 0 < p*b^2 - p + 3 + 2*b := by nlinarith
  have hsq : (p*b^2 - p + 3 + 2*b)^2 ≤ (2*t*b + 2*b)^2 := by
    exact pow_le_pow_left₀ hY.le hX 2
  have h4 : (2*t*b + 2*b)^2 ≤ 4*b^2*(2*p*b - 1) := by
    have : (t+1)^2 ≤ 2*p*b - 1 := by linarith
    have e : (2*t*b + 2*b)^2 = 4*b^2*(t+1)^2 := by ring
    rw [e]; exact mul_le_mul_of_nonneg_left this (by positivity)
  obtain ⟨e, rfl⟩ : ∃ e, b = e + 2 := ⟨b - 2, by ring⟩
  obtain ⟨f, rfl⟩ : ∃ f, p = f + 3 := ⟨p - 3, by ring⟩
  have he : 0 ≤ e := by linarith
  have hf : 0 ≤ f := by linarith
  have := le_trans hsq h4
  ring_nf at this
  nlinarith [mul_nonneg he hf, mul_nonneg (mul_nonneg he hf) he, mul_nonneg (mul_nonneg he he) he,
    mul_nonneg (mul_nonneg he hf) hf, mul_nonneg (mul_nonneg (mul_nonneg he hf) he) he,
    mul_nonneg (mul_nonneg (mul_nonneg he hf) hf) he, mul_nonneg (mul_nonneg (mul_nonneg he he) he) he,
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg he hf) hf) he) he,
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg he hf) he) he) he,
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg he hf) hf) he) he) he,
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg he hf) hf) he) he) he,
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg he hf) hf) he) hf, mul_nonneg he he, mul_nonneg hf hf]

lemma cs_spec (n : ℕ) (hn : 0 < n) : (ceilSqrt n - 1)^2 < n ∧ n ≤ ceilSqrt n ^ 2 := by
  unfold ceilSqrt
  rw [if_neg (by omega)]
  have h1 := Nat.sqrt_le' (n-1)
  have h2 := Nat.lt_succ_sqrt' (n-1)
  simp only [Nat.add_sub_cancel]
  constructor
  · omega
  · simp only [Nat.succ_eq_add_one] at h2; omega

lemma cs_eq (n c : ℕ) (hc : 0 < c) (h1 : (c-1)^2 < n) (h2 : n ≤ c^2) : ceilSqrt n = c := by
  unfold ceilSqrt
  have hn : n ≠ 0 := by intro h; subst h; omega
  rw [if_neg hn]
  have : c - 1 = Nat.sqrt (n-1) := by
    rw [Nat.eq_sqrt']
    constructor
    · omega
    · have : c - 1 + 1 = c := by omega
      rw [this]; omega
  omega

lemma sq_ne (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (m : ℕ) : m ^ 2 ≠ 2 * p := by
  intro h
  have he : Even (m^2) := ⟨p, by omega⟩
  have hm : Even m := (Nat.even_pow' (by norm_num)).mp he
  obtain ⟨k, rfl⟩ := hm
  have : 2 * (k * k) = p := by nlinarith
  have hd : 2 ∣ p := ⟨k*k, this.symm⟩
  rcases (Nat.dvd_prime hp).mp hd with h | h
  · omega
  · exact h2 h.symm

lemma not_two (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) : ¬ passes p 2 := by
  intro h
  obtain ⟨t, ht⟩ := h
  have hpos : 0 < p * 2 := by have := hp.pos; omega
  have hle := (cs_spec (p*2) hpos).2
  generalize ceilSqrt (p * 2) = c at ht hle
  have heq : c^2 = p*2 + t*t := by omega
  obtain ⟨m, rfl⟩ : Odd p := hp.odd_of_ne_two h2
  have := congrArg (fun x : ℕ => (x : ZMod 4)) heq
  push_cast at this
  revert this
  generalize (c : ZMod 4) = x
  generalize (t : ZMod 4) = y
  generalize (m : ZMod 4) = z
  revert x y z
  decide

lemma passes_odd (p q : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (hq : Odd q) (hqp : q ≤ p)
    (hth : p + 2 - 2 * Nat.sqrt (2*p) ≤ q) : passes p q := by
  have hpo : Odd p := hp.odd_of_ne_two h2
  obtain ⟨u, hu⟩ : ∃ u, p = q + 2*u := by
    obtain ⟨a, ha⟩ := hpo; obtain ⟨b, hb⟩ := hq; exact ⟨a - b, by omega⟩
  set s := Nat.sqrt (2*p) with hs
  have hus : u + 1 ≤ s := by omega
  have hs2 := Nat.sqrt_le' (2*p)
  rw [← hs] at hs2
  have hlt : (u+1)^2 < 2*p := by
    have : (u+1)^2 ≤ s^2 := Nat.pow_le_pow_left hus 2
    have := sq_ne p hp h2 (u+1)
    omega
  have hq1 : 1 ≤ q := hq.pos
  have hc : ceilSqrt (p*q) = q + u := by
    apply cs_eq
    · omega
    · subst hu
      obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
      have : q' + 1 + u - 1 = q' + u := by omega
      rw [this]; nlinarith
    · subst hu; nlinarith
  unfold passes
  rw [hc]
  refine ⟨u, ?_⟩
  subst hu
  have : (q + u)^2 = (q + 2*u)*q + u*u := by ring
  omega

lemma lower (p q : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (hq : 0 < q) (h : passes p q) :
    p + 2 - 2 * Nat.sqrt (2*p) ≤ q := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  set s := Nat.sqrt (2*p) with hs
  have hs2 : 2 ≤ s := by rw [hs, Nat.le_sqrt]; omega
  obtain ⟨t, ht⟩ := h
  have hpos : 0 < p * q := Nat.mul_pos hp.pos hq
  have hspec := cs_spec (p*q) hpos
  generalize ceilSqrt (p * q) = c at ht hspec
  obtain ⟨h1, hle⟩ := hspec
  have heq : c^2 = p*q + t*t := by omega
  have htc : t < c := by
    by_contra hcon
    push Not at hcon
    have : c^2 ≤ t*t := by nlinarith
    omega
  obtain ⟨d, rfl⟩ : ∃ d, c = d + t := ⟨c - t, by omega⟩
  have hd : 0 < d := by omega
  have hprod : d * (d + 2*t) = p * q := by nlinarith
  have hdv : p ∣ d * (d + 2*t) := ⟨q, hprod⟩
  rcases (Nat.Prime.dvd_mul hp).mp hdv with ⟨a, ha⟩ | ⟨b, hb⟩
  · subst ha
    have ha0 : 0 < a := by rcases Nat.eq_zero_or_pos a with h | h <;> simp_all
    have : q = a * (p * a + 2 * t) := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      rw [← hprod]; ring
    have : p ≤ q := by rw [this]; nlinarith
    omega
  · rw [hb] at hprod
    have hq' : q = d * b := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      rw [← hprod]; ring
    have hb0 : 0 < b := by rcases Nat.eq_zero_or_pos b with h | h <;> simp_all
    have hcond : (t+1)^2 < 2*(p*b) := by
      obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      have e : d' + 1 + t - 1 = d' + t := by omega
      rw [e] at h1
      nlinarith
    rcases Nat.lt_or_ge b 2 with hb1 | hb1
    · have hb1' : b = 1 := by omega
      subst hb1'
      have : t + 1 ≤ s := by rw [hs, Nat.le_sqrt']; omega
      omega
    · by_contra hcon
      push Not at hcon
      have h3 : d * b + 3 ≤ p := by omega
      apply poly (p : ℤ) (b : ℤ) (t : ℤ) (d : ℤ) (by exact_mod_cast hb1) (by exact_mod_cast hp3)
        (by exact_mod_cast hb) (by exact_mod_cast (by rw [mul_assoc]; exact hcond))
      have : ((d * b + 3 : ℕ) : ℤ) ≤ (p : ℤ) := by exact_mod_cast h3
      push_cast at this; linarith

lemma sqrt3 : Nat.sqrt 3 = 1 := (Nat.eq_sqrt'.mpr ⟨by norm_num, by norm_num⟩).symm
lemma sqrt1 : Nat.sqrt 1 = 1 := (Nat.eq_sqrt'.mpr ⟨by norm_num, by norm_num⟩).symm
lemma sqrt6 : Nat.sqrt 6 = 2 := (Nat.eq_sqrt'.mpr ⟨by norm_num, by norm_num⟩).symm
lemma sqrt10 : Nat.sqrt 10 = 3 := (Nat.eq_sqrt'.mpr ⟨by norm_num, by norm_num⟩).symm
lemma sqrt14 : Nat.sqrt 14 = 3 := (Nat.eq_sqrt'.mpr ⟨by norm_num, by norm_num⟩).symm

lemma two_passes : passes 2 2 := by
  unfold passes ceilSqrt
  simp [sqrt3]

lemma two_one : ¬ passes 2 1 := by
  unfold passes ceilSqrt
  simp only [mul_one, OfNat.ofNat_ne_zero, if_false]
  have : Nat.sqrt (2 - 1) = 1 := sqrt1
  rw [this]
  rintro ⟨r, hr⟩
  norm_num at hr
  have hr1 : r ≤ 1 := by nlinarith
  interval_cases r <;> omega

end A145281Aux

open A145281Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a145281.main := by
  classical
  intro p hp
  by_cases h2 : p = 2
  · subst h2
    have hth : OMA.S_oeis_a145281.threshold 2 = 2 := by simp [OMA.S_oeis_a145281.threshold]
    rw [hth]
    have hlp : ∀ r : ℕ, r.Prime → 2 ≤ r := fun r hr => hr.two_le
    refine ⟨⟨⟨by norm_num, two_passes⟩, ?_⟩, ⟨2, ⟨⟨Nat.prime_two, two_passes⟩, ?_⟩,
      ⟨⟨Nat.prime_two, le_rfl, Or.inl rfl⟩, ?_⟩⟩, ?_⟩
    · rintro q ⟨hq, hpq⟩
      by_contra hc
      have : q = 1 := by omega
      subst this; exact two_one hpq
    · rintro r ⟨hr, _⟩; exact hlp r hr
    · rintro r ⟨hr, _⟩; exact hlp r hr
    · have hiff : (2 ≠ 3 ∧ 2 ≠ 5) := by norm_num
      refine iff_of_true ?_ hiff
      exact ⟨2, ⟨⟨Nat.prime_two, two_passes⟩, fun r ⟨hr, _⟩ => hlp r hr⟩,
        ⟨⟨Nat.prime_two, le_rfl⟩, fun r ⟨hr, _⟩ => hlp r hr⟩⟩
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hth : OMA.S_oeis_a145281.threshold p = p + 2 - 2 * Nat.sqrt (2*p) := by
      simp [OMA.S_oeis_a145281.threshold, h2]
    rw [hth]
    set s := Nat.sqrt (2*p) with hs
    have hs2 := Nat.sqrt_le' (2*p)
    rw [← hs] at hs2
    have hs1 : 2 ≤ s := by rw [hs, Nat.le_sqrt]; omega
    have hsp : 2 * s < p + 2 := by nlinarith
    have hpo : Odd p := hp.odd_of_ne_two h2
    have hthodd : Odd (p + 2 - 2 * s) := by
      obtain ⟨a, ha⟩ := hpo; exact ⟨a + 1 - s, by omega⟩
    have hthp : p + 2 - 2 * s ≤ p := by omega
    have hex : ∃ r, r.Prime ∧ p + 2 - 2 * s ≤ r ∧ 2 < r := ⟨p, hp, hthp, by omega⟩
    have hr := Nat.find_spec hex
    have hrmin := fun m => @Nat.find_min' _ _ hex m
    set r := Nat.find hex with hrdef
    have hrp : r ≤ p := hrmin p ⟨hp, hthp, by omega⟩
    have hrpass : OMA.S_oeis_a145281.passes p r :=
      passes_odd p r hp h2 (hr.1.odd_of_ne_two (by omega)) hrp hr.2.1
    have hleast1 : IsLeast {r : ℕ | r.Prime ∧ OMA.S_oeis_a145281.passes p r} r := by
      refine ⟨⟨hr.1, hrpass⟩, ?_⟩
      rintro r' ⟨hr', hpr'⟩
      have h1 := lower p r' hp h2 hr'.pos hpr'
      have h2' : r' ≠ 2 := by rintro rfl; exact not_two p hp h2 hpr'
      have := hr'.two_le
      exact hrmin r' ⟨hr', h1, by omega⟩
    refine ⟨⟨⟨by omega, passes_odd p _ hp h2 hthodd hthp le_rfl⟩, ?_⟩, ⟨r, hleast1, ?_⟩, ?_⟩
    · rintro q ⟨hq, hpq⟩; exact lower p q hp h2 hq hpq
    · refine ⟨⟨hr.1, hr.2.1, Or.inr hr.2.2⟩, ?_⟩
      rintro r' ⟨hr', h1, h3⟩
      rcases h3 with h3 | h3
      · exact absurd h3 h2
      · exact hrmin r' ⟨hr', h1, h3⟩
    · constructor
      · rintro ⟨q, hq1, hq2⟩
        have key : p + 2 - 2 * s ≤ 2 → False := by
          intro hle
          have := hq2.2 ⟨Nat.prime_two, hle⟩
          have hq2' := hq1.1.1.two_le
          have : q = 2 := by omega
          subst this; exact not_two p hp h2 hq1.1.2
        constructor
        · rintro rfl
          apply key
          rw [hs]
          have : (2:ℕ) * 3 = 6 := rfl
          rw [this, sqrt6]
          norm_num
        · rintro rfl
          apply key
          rw [hs]
          have : (2:ℕ) * 5 = 10 := rfl
          rw [this, sqrt10]
          norm_num
      · rintro ⟨h3, h5⟩
        have hth3 : 3 ≤ p + 2 - 2 * s := by
          by_cases hp9 : 9 ≤ p
          · have : 2 * s + 1 ≤ p := by
              by_contra hc
              push Not at hc
              nlinarith
            omega
          · have hp7 : p = 7 := by
              obtain ⟨a, ha⟩ := hpo
              omega
            rw [hs, hp7]
            have : (2:ℕ) * 7 = 14 := rfl
            rw [this, sqrt14]
        refine ⟨r, hleast1, ⟨hr.1, hr.2.1⟩, ?_⟩
        rintro r' ⟨hr', h1⟩
        exact hrmin r' ⟨hr', h1, by omega⟩
