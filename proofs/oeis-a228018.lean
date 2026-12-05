import OMAStatements.S_oeis_a228018
import Mathlib

/-!
Proof of both claims of Pontus von Brömssen.

* If `p = 2^m - 1` is prime then `p^2` is a non-prime prime power whose proper divisors `1, p`
  sum to `2^m`, again a non-prime prime power (`m ≥ 2`).
* An even term would be `2^k` with `k ≥ 2`, whose proper divisors sum to `2^k - 1`. That number is
  neither `1` nor a prime power `r^j` with `j ≥ 2`: for even `j`, `r^j ≡ 1 (mod 4)` while
  `2^k - 1 ≡ 3 (mod 4)`; for odd `j`, `r + 1 = 2^a` divides `r^j + 1 = 2^k`, and
  `r^j + 1 ≡ r + 1 = 2^a (mod 2^(a+1))` (as `2^(a+1) ∣ r^2 - 1`), forcing `2^k ≤ 2^a`, i.e.
  `r^j ≤ r`, impossible. (This elementary case of Catalan's equation replaces the appeal to
  Mihăilescu's theorem in the entry.)
-/

namespace OMA.A228018Proof

open OMA.S_oeis_a228018

theorem sum_pd_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ∑ d ∈ (p ^ k).properDivisors, d = ∑ i ∈ Finset.range k, p ^ i := by
  rw [Nat.properDivisors_prime_pow hp, Finset.sum_map]
  rfl

theorem geom2 (k : ℕ) : ∑ i ∈ Finset.range k, 2 ^ i + 1 = 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega

theorem sq_not_prime (x : ℕ) {n : ℕ} (hn : 2 ≤ n) : ¬ (x ^ n).Prime := by
  intro h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h' : (x * x ^ (m + 1)).Prime := by
    rw [show x * x ^ (m + 1) = x ^ (m + 2) by ring]; exact h
  rcases Nat.prime_mul_iff.mp h' with ⟨hx, h1⟩ | ⟨h2, hx1⟩
  · have : x = 1 := by
      rcases Nat.pow_eq_one.mp h1 with h | h
      · exact h
      · omega
    exact Nat.not_prime_one (this ▸ hx)
  · subst hx1; exact absurd (by simpa using h2) Nat.not_prime_one

theorem a025475_pow {q k : ℕ} (hq : q.Prime) (hk : 2 ≤ k) : a025475 (q ^ k) :=
  Or.inr ⟨⟨q, k, hq.prime, by omega, rfl⟩, sq_not_prime q hk⟩

/-- The elementary case of Catalan's equation: `r^j + 1 = 2^k` has no solution with `r` prime,
`j ≥ 2`, `k ≥ 2`. -/
theorem no_catalan (r j k : ℕ) (hr : r.Prime) (hj : 2 ≤ j) (hk : 2 ≤ k) (h : r ^ j + 1 = 2 ^ k) :
    False := by
  rcases hr.eq_two_or_odd' with rfl | hodd
  · obtain ⟨a, ha⟩ : 2 ∣ 2 ^ j := dvd_pow_self 2 (by omega)
    obtain ⟨b, hb⟩ : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
    omega
  have hr3 : 3 ≤ r := by
    have := hr.two_le
    rcases hodd with ⟨c, hc⟩
    omega
  rcases Nat.even_or_odd j with ⟨t, ht⟩ | hjo
  · -- even exponent: an odd square plus one is not divisible by 4
    obtain ⟨v, hv⟩ : Odd (r ^ t) := hodd.pow
    have e1 : r ^ j + 1 = 4 * (v * v + v) + 2 := by
      rw [ht, ← two_mul, pow_mul', hv]; ring
    obtain ⟨c, hc⟩ : 4 ∣ 2 ^ k := by
      rw [show k = 2 + (k - 2) by omega, pow_add]; exact Dvd.intro _ rfl
    generalize v * v + v = w at e1
    omega
  · -- odd exponent
    have hdvd : r + 1 ∣ 2 ^ k := by
      have := Odd.nat_add_dvd_pow_add_pow r 1 hjo
      rw [one_pow, h] at this
      exact this
    obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdvd
    obtain ⟨t, ht⟩ := hjo
    -- 2^(a+1) ∣ r^2 - 1
    obtain ⟨e, he⟩ : Even (r - 1) := by
      rcases hodd with ⟨c, hc⟩
      exact ⟨c, by omega⟩
    have h2 : 2 ^ (a + 1) ∣ r ^ 2 - 1 := by
      have : r ^ 2 - 1 = (r + 1) * (r - 1) := by
        have : 1 ≤ r := by omega
        zify [this, Nat.one_le_pow 2 r (by omega)]
        ring
      rw [this, ha, he, pow_succ]
      exact ⟨e, by ring⟩
    have h3 : 2 ^ (a + 1) ∣ (r ^ 2) ^ t - 1 := by
      have := Nat.sub_dvd_pow_sub_pow (r ^ 2) 1 t
      rw [one_pow] at this
      exact h2.trans this
    have hrt : 1 ≤ (r ^ 2) ^ t := Nat.one_le_pow _ _ (by positivity)
    have h4 : 2 ^ (a + 1) ∣ r ^ j - r := by
      have : r ^ j - r = r * ((r ^ 2) ^ t - 1) := by
        rw [ht, Nat.mul_sub, mul_one, ← pow_mul, pow_succ, mul_comm]
      rw [this]
      exact Dvd.dvd.mul_left h3 r
    have hrj : r ≤ r ^ j := Nat.le_self_pow (by omega) r
    by_cases hka : a + 1 ≤ k
    · have h5 : 2 ^ (a + 1) ∣ r ^ j + 1 := by
        rw [h]; exact Nat.pow_dvd_pow 2 hka
      have h6 : 2 ^ (a + 1) ∣ (r ^ j + 1) - (r ^ j - r) := Nat.dvd_sub h5 h4
      rw [show r ^ j + 1 - (r ^ j - r) = r + 1 by omega, ha] at h6
      have := Nat.le_of_dvd (by positivity) h6
      rw [pow_succ] at this
      have : 0 < 2 ^ a := by positivity
      omega
    · have hle : 2 ^ k ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hsq : r * r ≤ r ^ j := by
        calc r * r = r ^ 2 := by ring
          _ ≤ r ^ j := Nat.pow_le_pow_right (by omega) hj
      have : r < r * r := by nlinarith
      omega

theorem part2 (n : ℕ) (hn : a228018 n) : Odd n := by
  rcases hn.1 with h1 | ⟨hpp, hnp⟩
  · subst h1; exact odd_one
  obtain ⟨q, k, hq, hk, rfl⟩ := hpp
  have hq' : q.Prime := Nat.prime_iff.mpr hq
  by_contra hodd
  have heven : Even (q ^ k) := Nat.not_odd_iff_even.mp hodd
  have h2q : 2 ∣ q := Nat.Prime.dvd_of_dvd_pow Nat.prime_two (even_iff_two_dvd.mp heven)
  have hq2 : q = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq').mp h2q).symm
  subst hq2
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have : k = 1 := by omega
    subst this
    exact hnp (by norm_num)
  have hs := hn.2
  rw [sum_pd_prime_pow Nat.prime_two k] at hs
  have hg := geom2 k
  rcases hs with hs1 | ⟨hpp2, hnp2⟩
  · rw [hs1] at hg
    have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk2
    omega
  · obtain ⟨r, j, hr, hj, hrj⟩ := hpp2
    have hr' : r.Prime := Nat.prime_iff.mpr hr
    have hj2 : 2 ≤ j := by
      by_contra hlt
      have : j = 1 := by omega
      subst this
      rw [pow_one] at hrj
      exact hnp2 (hrj ▸ hr')
    rw [← hrj] at hg
    exact no_catalan r j k hr' hj2 hk2 hg

theorem part1 (p : ℕ) (hp : p.Prime) (hm : ∃ m : ℕ, p = 2 ^ m - 1) : a228018 (p ^ 2) := by
  obtain ⟨m, hm⟩ := hm
  have hp2 := hp.two_le
  have hm2 : 2 ≤ m := by
    by_contra hlt
    interval_cases m <;> simp at hm <;> omega
  refine ⟨a025475_pow hp le_rfl, ?_⟩
  rw [sum_pd_prime_pow hp 2]
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have : ∑ i ∈ Finset.range 2, p ^ i = 2 ^ m := by
    simp [Finset.sum_range_succ]
    omega
  rw [this]
  exact a025475_pow Nat.prime_two hm2

end OMA.A228018Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a228018.main :=
  ⟨OMA.A228018Proof.part1, OMA.A228018Proof.part2⟩
