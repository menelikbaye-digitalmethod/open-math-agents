import OMAReductions.R_oeis_a365416_R1
import Mathlib

/-! Proof of `H1`.

Modulo `3` the second prime power is a power of `3` (unless `p = 3`, which gives `11`).  So
`p ^ 2 + 2 = 3 ^ b`.  Every representation `a ^ 2 + 2 * c ^ 2 = 3 ^ b` with `3 ∤ a` comes, up to
signs, from `(1 + √-2) ^ b` (descent: multiply by `1 - √-2` and divide by `3`).  So the
coefficient of `√-2` in `(1 + √-2) ^ b` is `1` or `-1`, and a `2`-adic computation
(`(1 + √-2) ^ (2 ^ k * t) = 1 + 2 ^ k * t * √-2` modulo `2 ^ (k + 1)` for `k ≥ 3`) shows this
happens only for `b = 1` and `b = 3`. -/

namespace OMA.A365416H1

/-- `1 + √-2`. -/
def θ : ℤ√(-2) := ⟨1, 1⟩

lemma re_succ (n : ℕ) : (θ ^ (n + 1)).re = (θ ^ n).re - 2 * (θ ^ n).im := by
  rw [pow_succ, Zsqrtd.re_mul]
  simp only [θ]
  ring

lemma im_succ (n : ℕ) : (θ ^ (n + 1)).im = (θ ^ n).re + (θ ^ n).im := by
  rw [pow_succ, Zsqrtd.im_mul]
  simp only [θ]
  ring

lemma three_dvd (n : ℕ) : (3 : ℤ) ∣ (θ ^ (n + 1)).re - (θ ^ (n + 1)).im :=
  ⟨-(θ ^ n).im, by rw [re_succ, im_succ]; ring⟩

/-- `(a, c)` is, up to the two signs, the pair of coordinates of `θ ^ b`. -/
def Q (b : ℕ) (a c : ℤ) : Prop :=
  (a = (θ ^ b).re ∧ c = (θ ^ b).im) ∨ (a = -(θ ^ b).re ∧ c = -(θ ^ b).im) ∨
  (a = (θ ^ b).re ∧ c = -(θ ^ b).im) ∨ (a = -(θ ^ b).re ∧ c = (θ ^ b).im)

lemma Q_neg {b : ℕ} {a c : ℤ} (h : Q b a c) : Q b a (-c) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr (Or.inr (Or.inl ⟨h1, by rw [h2]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h1, by rw [h2, neg_neg]⟩))
  · exact Or.inl ⟨h1, by rw [h2, neg_neg]⟩
  · exact Or.inr (Or.inl ⟨h1, by rw [h2]⟩)

lemma aux3 : ∀ u v : ZMod 3, u ^ 2 + 2 * v ^ 2 = 0 →
    (u = 0 → v = 0) ∧ (u ≠ 0 → u - v = 0 ∨ u + v = 0) := by decide

lemma mod3 (x y : ℤ) (h : (3 : ℤ) ∣ x ^ 2 + 2 * y ^ 2) (hx : (3 : ℤ) ∣ x) : (3 : ℤ) ∣ y := by
  have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr h
  have hx0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hx
  push_cast at h0
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp ((aux3 _ _ h0).1 hx0)

lemma mod3' (x y : ℤ) (h : (3 : ℤ) ∣ x ^ 2 + 2 * y ^ 2) (hx : ¬ (3 : ℤ) ∣ x) :
    (3 : ℤ) ∣ x - y ∨ (3 : ℤ) ∣ x + y := by
  have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr h
  have hx0 : ((x : ℤ) : ZMod 3) ≠ 0 := fun hh => hx ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hh)
  push_cast at h0
  rcases (aux3 _ _ h0).2 hx0 with h1 | h1
  · left
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
    push_cast
    exact h1
  · right
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
    push_cast
    exact h1

lemma step_aux (b : ℕ) (hb : 1 ≤ b)
    (ih : ∀ a c : ℤ, a ^ 2 + 2 * c ^ 2 = 3 ^ b → ¬ (3 : ℤ) ∣ a → Q b a c)
    (a c : ℤ) (h : a ^ 2 + 2 * c ^ 2 = 3 ^ (b + 1)) (ha : ¬ (3 : ℤ) ∣ a)
    (hd : (3 : ℤ) ∣ a - c) : Q (b + 1) a c := by
  obtain ⟨u, hu⟩ := hd
  have hc : c = a - 3 * u := by linarith
  subst hc
  have h' : (a - 2 * u) ^ 2 + 2 * (-u) ^ 2 = 3 ^ b := by
    have h3 : (3 : ℤ) ^ (b + 1) = 3 * 3 ^ b := pow_succ' 3 b
    nlinarith [h, h3]
  have ha' : ¬ (3 : ℤ) ∣ a - 2 * u := by
    intro h3
    have h3b : (3 : ℤ) ∣ (a - 2 * u) ^ 2 + 2 * (-u) ^ 2 := by
      rw [h']
      exact dvd_pow_self 3 (by omega)
    have hu3 : (3 : ℤ) ∣ -u := mod3 _ _ h3b h3
    apply ha
    have e : a = (a - 2 * u) + (-2) * (-u) := by ring
    rw [e]
    exact dvd_add h3 (dvd_mul_of_dvd_right hu3 _)
  have hq := ih _ _ h' ha'
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  obtain ⟨v, hv⟩ := three_dvd b'
  rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    rw [re_succ (b' + 1), im_succ (b' + 1)]
    constructor <;> linarith
  · right; left
    rw [re_succ (b' + 1), im_succ (b' + 1)]
    constructor <;> linarith
  · exfalso
    apply ha
    exact ⟨v + (θ ^ (b' + 1)).im, by linarith⟩
  · exfalso
    apply ha
    exact ⟨-v - (θ ^ (b' + 1)).im, by linarith⟩

lemma descent : ∀ b : ℕ, 1 ≤ b → ∀ a c : ℤ, a ^ 2 + 2 * c ^ 2 = 3 ^ b → ¬ (3 : ℤ) ∣ a →
    Q b a c := by
  intro b hb
  induction b, hb using Nat.le_induction with
  | base =>
    intro a c h _
    have hc1 : c ^ 2 ≤ 1 := by nlinarith [sq_nonneg a]
    have ha1 : a ^ 2 ≤ 3 := by nlinarith [sq_nonneg c]
    have hc2 : -1 ≤ c := by nlinarith
    have hc3 : c ≤ 1 := by nlinarith
    have ha2 : -1 ≤ a := by nlinarith
    have ha3 : a ≤ 1 := by nlinarith
    interval_cases a <;> interval_cases c <;>
      first
        | (exfalso; norm_num at h; done)
        | (simp [Q, θ]; done)
  | succ b hb ih =>
    intro a c h ha
    have h3 : (3 : ℤ) ∣ a ^ 2 + 2 * c ^ 2 := by
      rw [h]
      exact dvd_pow_self 3 (by omega)
    rcases mod3' a c h3 ha with hd | hd
    · exact step_aux b hb ih a c h ha hd
    · have hq := step_aux b hb ih a (-c) (by rw [neg_sq]; exact h) ha
        (by rw [sub_neg_eq_add]; exact hd)
      have := Q_neg hq
      rwa [neg_neg] at this

lemma pow8 : θ ^ 8 = ⟨17, 56⟩ := by decide

lemma dyadic (k : ℕ) : ∃ i j : ℤ, (θ ^ (2 ^ (k + 3))).re = 1 + 2 ^ (k + 4) * i ∧
    (θ ^ (2 ^ (k + 3))).im = 2 ^ (k + 3) + 2 ^ (k + 4) * j := by
  induction k with
  | zero =>
    refine ⟨1, 3, ?_, ?_⟩
    · rw [show (2 : ℕ) ^ (0 + 3) = 8 from rfl, pow8]; norm_num
    · rw [show (2 : ℕ) ^ (0 + 3) = 8 from rfl, pow8]; norm_num
  | succ k ih =>
    obtain ⟨i, j, hU, hV⟩ := ih
    have e : θ ^ (2 ^ (k + 1 + 3)) = θ ^ (2 ^ (k + 3)) * θ ^ (2 ^ (k + 3)) := by
      rw [← pow_add]
      congr 1
      ring
    refine ⟨i + 2 ^ (k + 3) * i ^ 2 - 2 ^ (k + 2) * (1 + 2 * j) ^ 2,
      j + 2 ^ (k + 3) * i * (1 + 2 * j), ?_, ?_⟩
    · rw [e, Zsqrtd.re_mul, hU, hV]; ring
    · rw [e, Zsqrtd.im_mul, hU, hV]; ring

lemma dyadic_mul (k t : ℕ) : ∃ i j : ℤ, (θ ^ (2 ^ (k + 3) * t)).re = 1 + 2 ^ (k + 4) * i ∧
    (θ ^ (2 ^ (k + 3) * t)).im = 2 ^ (k + 3) * (t : ℤ) + 2 ^ (k + 4) * j := by
  obtain ⟨i1, j1, hU1, hV1⟩ := dyadic k
  induction t with
  | zero => exact ⟨0, 0, by simp, by simp⟩
  | succ t ih =>
    obtain ⟨i, j, hU, hV⟩ := ih
    have e : θ ^ (2 ^ (k + 3) * (t + 1)) = θ ^ (2 ^ (k + 3) * t) * θ ^ (2 ^ (k + 3)) := by
      rw [← pow_add]
      congr 1
    refine ⟨i + i1 + 2 ^ (k + 4) * i * i1 - (2 ^ (k + 3) * (t : ℤ) + 2 ^ (k + 4) * j) * (1 + 2 * j1),
      j1 + i * (2 ^ (k + 3) + 2 ^ (k + 4) * j1) + j
        + (2 ^ (k + 3) * (t : ℤ) + 2 ^ (k + 4) * j) * i1, ?_, ?_⟩
    · rw [e, Zsqrtd.re_mul, hU, hV, hU1, hV1]; ring
    · rw [e, Zsqrtd.im_mul, hU, hV, hU1, hV1]; push_cast; ring

lemma im_ne (A B w i s j ε : ℤ) (hw : w ≠ 0) (hA : A % 2 = 1)
    (hc : ε - B = 0 ∨ (ε - B) % 8 ≠ 0) :
    (1 + 16 * w * i) * B + (8 * w * (2 * s + 1) + 16 * w * j) * A ≠ ε := by
  intro h
  have h8 : 8 * (w * (2 * (i * B) + 2 * (s * A) + A + 2 * (j * A))) = ε - B := by
    linear_combination h
  rcases hc with hz | hz
  · rw [hz] at h8
    have h0 : w * (2 * (i * B) + 2 * (s * A) + A + 2 * (j * A)) = 0 := by linarith
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact hw h1
    · omega
  · omega

lemma tab (r : ℕ) (hr : r < 8) : (θ ^ r).re % 2 = 1 ∧
    ∀ ε : ℤ, ε = 1 ∨ ε = -1 → (ε - (θ ^ r).im = 0 ∨ (ε - (θ ^ r).im) % 8 ≠ 0) := by
  interval_cases r <;> refine ⟨by decide, ?_⟩ <;> rintro ε (rfl | rfl) <;> decide

lemma small (r : ℕ) (hr : r < 8) (h : (θ ^ r).im = 1 ∨ (θ ^ r).im = -1) : r = 1 ∨ r = 3 := by
  interval_cases r <;> revert h <;> decide

lemma im_pm_one (n : ℕ) (h : (θ ^ n).im = 1 ∨ (θ ^ n).im = -1) : n = 1 ∨ n = 3 := by
  obtain ⟨m, r, hr, rfl⟩ : ∃ m r, r < 8 ∧ n = 8 * m + r :=
    ⟨n / 8, n % 8, Nat.mod_lt _ (by norm_num), by omega⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [mul_zero, zero_add] at h ⊢
    exact small r hr h
  · exfalso
    obtain ⟨k, t, ht, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hm.ne'
    obtain ⟨s, rfl⟩ := ht
    obtain ⟨i, j, hU, hV⟩ := dyadic_mul k (2 * s + 1)
    have e : θ ^ (8 * (2 ^ k * (2 * s + 1)) + r) = θ ^ (2 ^ (k + 3) * (2 * s + 1)) * θ ^ r := by
      rw [← pow_add]
      congr 1
      ring
    obtain ⟨hA, hB⟩ := tab r hr
    have him : (θ ^ (8 * (2 ^ k * (2 * s + 1)) + r)).im =
        (1 + 16 * 2 ^ k * i) * (θ ^ r).im
          + (8 * 2 ^ k * (2 * (s : ℤ) + 1) + 16 * 2 ^ k * j) * (θ ^ r).re := by
      rw [e, Zsqrtd.im_mul, hU, hV]
      push_cast
      ring
    rw [him] at h
    rcases h with h | h
    · exact im_ne _ _ (2 ^ k) i s j 1 (by positivity) hA (hB 1 (Or.inl rfl)) h
    · exact im_ne _ _ (2 ^ k) i s j (-1) (by positivity) hA (hB (-1) (Or.inr rfl)) h

end OMA.A365416H1

open OMA.A365416H1

theorem OMA.solution : OMA.R_oeis_a365416_R1.H1 := by
  intro k p q b hk hp hq hb h1 h2
  have hpq : p ^ 2 + 2 = q ^ b := by omega
  have hq3 : q = 3 := by
    by_cases hp3 : p = 3
    · subst hp3
      exfalso
      have h11 : q ∣ 11 := by
        have : q ∣ q ^ b := dvd_pow_self q (by omega)
        rw [← hpq] at this
        exact this
      have hq11 : q = 11 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h11
      subst hq11
      have h3 : 11 ^ 3 ≤ 11 ^ b := Nat.pow_le_pow_right (by norm_num) hb
      norm_num at h3 hpq
      omega
    · have h3p : ¬ 3 ∣ p := fun h =>
        hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
      have hdvd : 3 ∣ q ^ b := by
        rw [← hpq]
        have hm : p % 3 = 1 ∨ p % 3 = 2 := by omega
        apply Nat.dvd_of_mod_eq_zero
        rcases hm with h | h <;> simp [Nat.add_mod, Nat.pow_mod, h]
      exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp
        (Nat.prime_three.dvd_of_dvd_pow hdvd)).symm
  subst hq3
  have hZ : ((p : ℤ)) ^ 2 + 2 * 1 ^ 2 = 3 ^ b := by
    have := congrArg (Nat.cast : ℕ → ℤ) hpq
    push_cast at this
    linarith
  have h3p : ¬ (3 : ℤ) ∣ (p : ℤ) := by
    intro h
    have h' : 3 ∣ p := by exact_mod_cast h
    have h4 : 3 ∣ p ^ 2 + 2 := by
      rw [hpq]
      exact dvd_pow_self 3 (by omega)
    have h5 : 3 ∣ p ^ 2 := dvd_pow h' (by norm_num)
    have h6 := (Nat.dvd_add_right h5).mp h4
    omega
  have hQ := descent b (by omega) p 1 hZ h3p
  have him : (θ ^ b).im = 1 ∨ (θ ^ b).im = -1 := by
    rcases hQ with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · left; linarith
    · right; linarith
    · right; linarith
    · left; linarith
  rcases im_pm_one b him with rfl | rfl
  · omega
  · norm_num at hpq
    have hp5 : p = 5 := by nlinarith
    subst hp5
    norm_num at h1
    omega
