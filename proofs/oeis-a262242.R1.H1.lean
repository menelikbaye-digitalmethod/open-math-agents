import OMAReductions.R_oeis_a262242_R1
import Mathlib

-- Step oeis-a262242.R1.H1: the 2-adic analysis of k (k + 1) = 2 ^ (x + 1) + 2 ^ (y + 1), x ≤ y.
-- Write y = x + d and A = 2 ^ (x + 1). The even one of k, k + 1 is A u with u odd, so
-- u (A u + 1) = 1 + 2 ^ d (k even) or u (A u - 1) = 1 + 2 ^ d (k odd). For u = 1 these give
-- y = 2 x + 1, k = 2 ^ (x + 1) and (x, y, k) = (1, 2, 3); for x = 0 and u > 1 an odd factor
-- 2 u ± 1 > 1 of a power of two appears. Otherwise 2 ^ d > A, so 2 ^ d = A C with C = 2 ^ D, and
-- A divides u ∓ 1. Writing u = A t ± 1, the equation reduces modulo 2 A to t ≡ ∓1 (mod 2 A); apart
-- from t = 1 in the odd case, which gives (1, 6, 11), this makes t ≥ 2 A - 1, hence C > 2 A ^ 4,
-- D ≥ 4 x + 6 and y ≥ 6 x + 7. The identity (2 k + 1) ^ 2 = 4 k (k + 1) + 1 gives the last equation.

namespace OMAa262242H1

theorem odd_dvd_two_pow {m d : ℕ} (hm : Odd m) (h : m ∣ 2 ^ d) : m = 1 :=
  Nat.Coprime.eq_one_of_dvd ((Nat.coprime_two_right.2 hm).pow_right d) h

theorem lt_of_pow_lt {m n : ℕ} (h : 2 ^ m < 2 ^ n) : m < n :=
  (Nat.pow_lt_pow_iff_right (by norm_num)).1 h

/-- A power of two that is at least `2 ^ m` is a multiple of it. -/
theorem dvd_of_pow_le {m n : ℕ} (h : 2 ^ m ≤ 2 ^ n) : 2 ^ m ∣ 2 ^ n :=
  Nat.pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by norm_num)).1 h)

theorem pos_of_mul_eq {a b c : ℕ} (h : a = b * c) (ha : 1 ≤ a) : 1 ≤ c := by
  rcases Nat.eq_zero_or_pos c with h0 | h0
  · rw [h0, mul_zero] at h
    omega
  · exact h0

/-- The case `k = 2 ^ (x + 1) u` (k even): `u (2 ^ (x + 1) u + 1) = 1 + 2 ^ d`. -/
theorem plus_case (x d u : ℕ) (h : u * (2 ^ (x + 1) * u + 1) = 1 + 2 ^ d) :
    (u = 1 ∧ d = x + 1) ∨ (1 ≤ x ∧ 5 * x + 7 ≤ d) := by
  rcases Nat.lt_or_ge u 2 with hu | hu
  · interval_cases u
    · exfalso
      have hpos : 0 < 1 + 2 ^ d := by positivity
      simp only [zero_mul] at h
      exact absurd h (Nat.ne_of_lt hpos)
    · left
      refine ⟨rfl, ?_⟩
      have h' : 2 ^ (x + 1) = 2 ^ d := by linarith
      exact (Nat.pow_right_injective le_rfl h').symm
  · right
    obtain ⟨w, rfl⟩ : ∃ w, u = w + 2 := ⟨u - 2, by omega⟩
    have hax : 2 ^ (x + 1) = 2 * 2 ^ x := by rw [pow_succ]; ring
    generalize ha : 2 ^ x = a at hax
    generalize hA : 2 ^ (x + 1) = A at h hax
    have ha1 : 1 ≤ a := by rw [← ha]; exact Nat.one_le_two_pow
    have hB : 2 ^ d = A * (w + 2) ^ 2 + (w + 1) := by
      have e : (w + 2) * (A * (w + 2) + 1) = A * (w + 2) ^ 2 + (w + 1) + 1 := by ring
      omega
    rcases Nat.eq_zero_or_pos x with hx0 | hx1
    · exfalso
      have hA' : A = 2 := by rw [← hA, hx0]; norm_num
      rw [hA'] at hB
      have hd : (2 * w + 3) ∣ 2 ^ d := ⟨w + 3, by rw [hB]; ring⟩
      have := odd_dvd_two_pow ⟨w + 1, by ring⟩ hd
      omega
    refine ⟨hx1, ?_⟩
    have ha2 : 2 ≤ a := by
      rw [← ha]
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ x := Nat.pow_le_pow_right (by norm_num) hx1
    have hdA : x + 1 < d := by
      apply lt_of_pow_lt
      rw [hA, hB]
      nlinarith [Nat.mul_le_mul_left A (show 4 ≤ (w + 2) ^ 2 by nlinarith)]
    obtain ⟨D, rfl⟩ : ∃ D, d = x + 1 + D := ⟨d - (x + 1), by omega⟩
    have hsplit : 2 ^ (x + 1 + D) = A * 2 ^ D := by rw [pow_add, hA]
    rw [hsplit] at hB
    generalize hC : 2 ^ D = C at hB
    have hApos : 0 < A := by omega
    -- A divides w + 1
    obtain ⟨t, ht⟩ : A ∣ w + 1 := by
      have h1 : A ∣ A * (w + 2) ^ 2 + (w + 1) := hB ▸ dvd_mul_right A C
      exact (Nat.dvd_add_right (dvd_mul_right A _)).1 h1
    have ht1 : 1 ≤ t := pos_of_mul_eq ht (by omega)
    have hC' : C = (A * t + 1) ^ 2 + t := by
      apply Nat.eq_of_mul_eq_mul_left hApos
      rw [hB, ht, show w + 2 = A * t + 1 by omega]
      ring
    -- 2A divides C, hence t + 1
    have h2A : 2 * A ∣ C := by
      have e2 : 2 * A = 2 ^ (x + 2) := by rw [← hA, pow_succ]; ring
      rw [e2, ← hC]
      apply dvd_of_pow_le
      rw [hC, ← e2, hC']
      nlinarith
    have hCsplit : C = 2 * A * (a * t * t + t) + (t + 1) := by
      rw [hC', hax]
      ring
    obtain ⟨s, hs⟩ : 2 * A ∣ t + 1 := by
      rw [hCsplit] at h2A
      exact (Nat.dvd_add_right (dvd_mul_right (2 * A) _)).1 h2A
    have hs1 : 1 ≤ s := pos_of_mul_eq hs (by omega)
    have h1 : 2 * A ≤ t + 1 := by
      calc 2 * A = 2 * A * 1 := (mul_one _).symm
        _ ≤ 2 * A * s := Nat.mul_le_mul_left _ hs1
        _ = t + 1 := hs.symm
    have hA4 : 4 ≤ A := by rw [hax]; omega
    have h2 : 3 * (A * A) ≤ 2 * (A * t) := by nlinarith [Nat.mul_le_mul_left (2 * A) h1]
    have h3 : 3 * (A * A) * (3 * (A * A)) ≤ 2 * (A * t) * (2 * (A * t)) := Nat.mul_le_mul h2 h2
    have hbig : 2 * A ^ 4 < C := by
      rw [hC']
      nlinarith
    have e4 : 2 * A ^ 4 = 2 ^ (4 * x + 5) := by rw [← hA]; ring
    rw [e4, ← hC] at hbig
    have := lt_of_pow_lt hbig
    omega

/-- The core of the case `k` odd, with `u = w + 2` and `x ≥ 1`: here `A = 2 ^ (x + 1) = 2 a`,
`2 ^ (x + 1 + D) = A C` with `C = 2 ^ D`, and `w + 3 = A t`, `C + t = (w + 2) ^ 2`. -/
theorem minus_core (x D a A C w t : ℕ) (ha : 2 ^ x = a) (hax : A = 2 * a) (hA : 2 ^ (x + 1) = A)
    (hC : 2 ^ D = C) (hx1 : 1 ≤ x) (ha2 : 2 ≤ a) (hA4 : 4 ≤ A) (hC2 : 2 ≤ C)
    (ht : w + 3 = A * t) (ht1 : 1 ≤ t) (hCt : C + t = (w + 2) ^ 2) :
    (w + 2 = 3 ∧ x = 1 ∧ x + 1 + D = 5) ∨ (5 * x + 7 ≤ x + 1 + D) := by
  obtain ⟨q, hq⟩ : ∃ q, q = a * t := ⟨_, rfl⟩
  have hP : w + 3 = 2 * q := by rw [ht, hax, hq]; ring
  have hqt : t ≤ q := by rw [hq]; exact Nat.le_mul_of_pos_left t (by omega)
  obtain ⟨r, hr⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  have hat : a * t = r + 1 := by rw [← hq, hr]
  -- C + (t - 1) = (w + 2)^2 - 1 = 4 (r + 1) r
  have hCq : C + (t - 1) = 4 * (r + 1) * r := by
    have hw : w + 2 = 2 * r + 1 := by omega
    rw [hw] at hCt
    have e6 : (2 * r + 1) ^ 2 = 4 * r * r + 4 * r + 1 := by ring
    have e7 : 4 * (r + 1) * r = 4 * r * r + 4 * r := by ring
    omega
  have h2A : 2 * A ∣ C + (t - 1) := ⟨t * r, by
    rw [hCq, hax]
    calc 4 * (r + 1) * r = 4 * (a * t) * r := by rw [hat]
      _ = 2 * (2 * a) * (t * r) := by ring⟩
  have e2 : 2 * A = 2 ^ (x + 2) := by rw [← hA, pow_succ]; ring
  rcases Nat.lt_or_ge C (2 * A) with hsmall | hlarge
  · -- C < 2A: then C ≤ A and t ≥ A + 1, impossible
    exfalso
    have hCA : C ≤ A := by
      rw [e2, ← hC] at hsmall
      have : D < x + 2 := lt_of_pow_lt hsmall
      rw [← hC, ← hA]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    obtain ⟨s, hs⟩ := h2A
    have hs1 : 1 ≤ s := pos_of_mul_eq hs (by omega)
    have hge : 2 * A ≤ C + (t - 1) := by
      calc 2 * A = 2 * A * 1 := (mul_one _).symm
        _ ≤ 2 * A * s := Nat.mul_le_mul_left _ hs1
        _ = C + (t - 1) := hs.symm
    have hr4 : 4 ≤ r := by omega
    have hbig : 8 * r ≤ 4 * (r + 1) * r := by nlinarith
    omega
  · -- C ≥ 2A: 2A divides C, so 2A divides t - 1
    have hCd : 2 * A ∣ C := by
      rw [e2, ← hC]
      apply dvd_of_pow_le
      rw [hC, ← e2]
      exact hlarge
    obtain ⟨s, hs⟩ : 2 * A ∣ t - 1 := (Nat.dvd_add_right hCd).1 h2A
    rcases Nat.eq_zero_or_pos s with hs0 | hs1
    · -- t = 1: C = 4 a (a - 1), which forces x = 1, C = 8, w = 1
      left
      rw [hs0, mul_zero] at hs
      have ht1' : t = 1 := by omega
      have hra : r + 1 = a := by rw [← hat, ht1', mul_one]
      have hC4 : C = 4 * (r + 1) * r := by
        rw [ht1'] at hCq
        simpa using hCq
      have hx1' : x = 1 := by
        by_contra hne
        have hx2 : 2 ≤ x := by omega
        have ha4 : 4 ≤ a := by
          rw [← ha]
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ x := Nat.pow_le_pow_right (by norm_num) hx2
        have hodd : Odd r := by
          have h2 : 2 ∣ a := by rw [← ha]; exact dvd_pow_self 2 (by omega)
          obtain ⟨c, hc⟩ := h2
          exact ⟨c - 1, by omega⟩
        have hdvd : r ∣ 2 ^ D := ⟨4 * (r + 1), by rw [hC, hC4]; ring⟩
        have := odd_dvd_two_pow hodd hdvd
        omega
      subst hx1'
      have ha' : a = 2 := by rw [← ha]; norm_num
      have hr1 : r = 1 := by omega
      have hC8 : C = 8 := by rw [hr1] at hC4; omega
      have hD3 : D = 3 := by
        have : 2 ^ D = 2 ^ 3 := by rw [hC, hC8]; norm_num
        exact Nat.pow_right_injective le_rfl this
      have hA' : A = 4 := by omega
      rw [hA', ht1'] at ht
      exact ⟨by omega, rfl, by omega⟩
    · -- t ≥ 2A + 1: C > 2 A^4
      right
      have htA : 2 * A + 1 ≤ t := by
        have : 2 * A ≤ 2 * A * s := Nat.le_mul_of_pos_right _ hs1
        omega
      obtain ⟨P, hPdef⟩ : ∃ P, P = A * t := ⟨_, rfl⟩
      have hPw : w + 3 = P := by rw [ht, hPdef]
      have hCeq : C + t + 2 * P = P * P + 1 := by
        have e8 : (w + 2) ^ 2 + 2 * (w + 3) = (w + 3) * (w + 3) + 1 := by ring
        rw [hPw] at e8
        omega
      have hPbig : 2 * (A * A) + A ≤ P := by
        rw [hPdef]
        nlinarith [Nat.mul_le_mul_left A htA]
      have htP : t ≤ P := by rw [hPdef]; exact Nat.le_mul_of_pos_left t (by omega)
      have hAA : 16 ≤ A * A := Nat.mul_le_mul hA4 hA4
      have h6 : 6 * P ≤ P * P := Nat.mul_le_mul_right P (by omega)
      have hsq : (2 * (A * A) + A) * (2 * (A * A) + A) ≤ P * P := Nat.mul_le_mul hPbig hPbig
      have hA3 : 0 ≤ 4 * A ^ 3 + A ^ 2 := Nat.zero_le _
      have hbig : 2 * A ^ 4 < C := by nlinarith
      have e4 : 2 * A ^ 4 = 2 ^ (4 * x + 5) := by rw [← hA]; ring
      rw [e4, ← hC] at hbig
      have := lt_of_pow_lt hbig
      omega

/-- The case `k + 1 = 2 ^ (x + 1) u` (k odd): `2 ^ (x + 1) u u = 1 + 2 ^ d + u`. -/
theorem minus_case (x d u : ℕ) (hu1 : 1 ≤ u) (h : 2 ^ (x + 1) * u * u = 1 + 2 ^ d + u) :
    (u = 1 ∧ x = 1 ∧ d = 1) ∨ (u = 3 ∧ x = 1 ∧ d = 5) ∨ (1 ≤ x ∧ 5 * x + 7 ≤ d) := by
  rcases Nat.lt_or_ge u 2 with hu | hu
  · -- u = 1: 2 ^ (x + 1) = 2 + 2 ^ d
    have hu' : u = 1 := by omega
    subst hu'
    left
    refine ⟨rfl, ?_⟩
    have e : 2 ^ (x + 1) = 2 + 2 ^ d := by linarith
    rcases Nat.eq_zero_or_pos d with hd0 | hd0
    · rw [hd0] at e
      have : 2 ∣ 2 ^ (x + 1) := dvd_pow_self 2 (by omega)
      omega
    · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      have e' : 2 ^ x = 1 + 2 ^ d' := by
        rw [pow_succ, pow_succ] at e
        omega
      rcases Nat.eq_zero_or_pos d' with hd'0 | hd'0
      · rw [hd'0] at e'
        have : x = 1 := by
          have : 2 ^ x = 2 ^ 1 := by rw [e']; norm_num
          exact Nat.pow_right_injective le_rfl this
        omega
      · exfalso
        have h2 : 2 ∣ 2 ^ d' := dvd_pow_self 2 (by omega)
        rcases Nat.eq_zero_or_pos x with hx0 | hx0
        · rw [hx0] at e'
          have : 1 ≤ 2 ^ d' := Nat.one_le_two_pow
          omega
        · have h2' : 2 ∣ 2 ^ x := dvd_pow_self 2 (by omega)
          omega
  · obtain ⟨w, rfl⟩ : ∃ w, u = w + 2 := ⟨u - 2, by omega⟩
    have hax : 2 ^ (x + 1) = 2 * 2 ^ x := by rw [pow_succ]; ring
    generalize ha : 2 ^ x = a at hax
    generalize hA : 2 ^ (x + 1) = A at h hax
    have ha1 : 1 ≤ a := by rw [← ha]; exact Nat.one_le_two_pow
    have hB : 2 ^ d + (w + 3) = A * (w + 2) ^ 2 := by
      have e : A * (w + 2) * (w + 2) = A * (w + 2) ^ 2 := by ring
      omega
    rcases Nat.eq_zero_or_pos x with hx0 | hx1
    · exfalso
      have hA' : A = 2 := by rw [← hA, hx0]; norm_num
      rw [hA'] at hB
      have hd : (2 * w + 5) ∣ 2 ^ d := ⟨w + 1, by
        have e2 : (2 * w + 5) * (w + 1) + (w + 3) = 2 * (w + 2) ^ 2 := by ring
        omega⟩
      have := odd_dvd_two_pow ⟨w + 2, by ring⟩ hd
      omega
    have ha2 : 2 ≤ a := by
      rw [← ha]
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ x := Nat.pow_le_pow_right (by norm_num) hx1
    have hA4 : 4 ≤ A := by rw [hax]; omega
    have hdA : x + 1 < d := by
      apply lt_of_pow_lt
      rw [hA]
      nlinarith [Nat.mul_le_mul_right ((w + 2) ^ 2) hA4,
        Nat.mul_le_mul_left A (show 4 ≤ (w + 2) ^ 2 by nlinarith)]
    obtain ⟨D, rfl⟩ : ∃ D, d = x + 1 + D := ⟨d - (x + 1), by omega⟩
    have hsplit : 2 ^ (x + 1 + D) = A * 2 ^ D := by rw [pow_add, hA]
    rw [hsplit] at hB
    have hD1 : 1 ≤ D := by omega
    have hC2 : 2 ≤ 2 ^ D := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ D := Nat.pow_le_pow_right (by norm_num) hD1
    generalize hC : 2 ^ D = C at hB hC2
    have hApos : 0 < A := by omega
    obtain ⟨t, ht⟩ : A ∣ w + 3 := by
      have h1 : A ∣ A * C + (w + 3) := hB ▸ dvd_mul_right A _
      exact (Nat.dvd_add_right (dvd_mul_right A C)).1 h1
    have ht1 : 1 ≤ t := pos_of_mul_eq ht (by omega)
    have hCt : C + t = (w + 2) ^ 2 := by
      apply Nat.eq_of_mul_eq_mul_left hApos
      rw [Nat.mul_add, ← ht]
      exact hB
    rcases minus_core x D a A C w t ha hax hA hC hx1 ha2 hA4 hC2 ht ht1 hCt with
      ⟨h1, h2, h3⟩ | h4
    · right
      left
      exact ⟨h1, h2, h3⟩
    · right
      right
      exact ⟨hx1, h4⟩

end OMAa262242H1

open OMAa262242H1 in
theorem OMA.solution : OMA.R_oeis_a262242_R1.H1 := by
  intro x y k hxy h
  have hsq : (2 * k + 1) ^ 2 = 2 ^ (y + 3) + 2 ^ (x + 3) + 1 := by
    have e : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
    rw [e, h]
    ring
  obtain ⟨d, rfl⟩ : ∃ d, y = x + d := ⟨y - x, by omega⟩
  have hsplit : 2 ^ (x + d + 1) = 2 ^ (x + 1) * 2 ^ d := by rw [← pow_add]; ring_nf
  rw [hsplit] at h
  have hApos : 0 < 2 ^ (x + 1) := by positivity
  rcases Nat.even_or_odd k with hk | hk
  · -- k even: 2 ^ (x + 1) divides k
    have hcop : Nat.Coprime (2 ^ (x + 1)) (k + 1) :=
      (Nat.coprime_two_left.2 hk.add_one).pow_left _
    have hdvd : 2 ^ (x + 1) ∣ k * (k + 1) := ⟨1 + 2 ^ d, by rw [h]; ring⟩
    obtain ⟨u, hu⟩ := hcop.dvd_of_dvd_mul_right hdvd
    have e : u * (2 ^ (x + 1) * u + 1) = 1 + 2 ^ d := by
      apply Nat.eq_of_mul_eq_mul_left hApos
      have e1 : k * (k + 1) = 2 ^ (x + 1) * (1 + 2 ^ d) := by rw [h]; ring
      rw [hu] at e1
      rw [← e1]
      ring
    rcases plus_case x d u e with ⟨rfl, rfl⟩ | ⟨hx, hd⟩
    · right; right; left
      exact ⟨by ring, by rw [hu, mul_one]⟩
    · right; right; right
      exact ⟨hx, by omega, hsq⟩
  · -- k odd: 2 ^ (x + 1) divides k + 1
    have hcop : Nat.Coprime (2 ^ (x + 1)) k := (Nat.coprime_two_left.2 hk).pow_left _
    have hdvd : 2 ^ (x + 1) ∣ k * (k + 1) := ⟨1 + 2 ^ d, by rw [h]; ring⟩
    obtain ⟨u, hu⟩ := hcop.dvd_of_dvd_mul_left hdvd
    have hu1 : 1 ≤ u := pos_of_mul_eq hu (by omega)
    have e : 2 ^ (x + 1) * u * u = 1 + 2 ^ d + u := by
      apply Nat.eq_of_mul_eq_mul_left hApos
      have e1 : k * (k + 1) = 2 ^ (x + 1) * (1 + 2 ^ d) := by rw [h]; ring
      have e2 : 2 ^ (x + 1) * (2 ^ (x + 1) * u * u) = (k + 1) * (k + 1) := by rw [hu]; ring
      have e3 : 2 ^ (x + 1) * (1 + 2 ^ d + u) = k * (k + 1) + (k + 1) := by
        rw [e1, hu]
        ring
      rw [e2, e3]
      ring
    rcases minus_case x d u hu1 e with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨hx, hd⟩
    · left
      refine ⟨rfl, rfl, ?_⟩
      norm_num at hu
      omega
    · right; left
      refine ⟨rfl, rfl, ?_⟩
      norm_num at hu
      omega
    · right; right; right
      exact ⟨hx, by omega, hsq⟩
