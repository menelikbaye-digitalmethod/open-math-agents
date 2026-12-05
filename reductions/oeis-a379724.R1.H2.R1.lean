import OMAReductions.R_oeis_a379724_R1

-- Reduction oeis-a379724.R1.H2.R1 of step oeis-a379724.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a379724_R1_H2_R1

open OMA.S_oeis_a379724 (sigma)
open OMA.R_oeis_a379724_R1 (le_sigma sigma_two_pow)

private theorem sigma_mul {x y : ℕ} (h : x.Coprime y) :
    sigma (x * y) = sigma x * sigma y :=
  h.sum_divisors_mul

private theorem sigma_eq_sum_proper (n : ℕ) :
    sigma n = (∑ d ∈ n.properDivisors, d) + n :=
  Nat.sum_divisors_eq_sum_properDivisors_add_self

private theorem odd_geom (p : ℕ) (hp : Odd p) (a : ℕ) :
    Odd (∑ i ∈ Finset.range (a + 1), p ^ i) ↔ Even a := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hpow : Odd (p ^ (a + 1)) := hp.pow
    rw [Finset.sum_range_succ, Nat.odd_add, ih]
    simp [Nat.not_even_iff_odd.mpr hpow, Nat.even_add_one]

private theorem odd_square_of_odd_sigma (n : ℕ) :
    Odd n → Odd (sigma n) → ∃ u : ℕ, Odd u ∧ n = u ^ 2 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => exact fun _ _ => ⟨1, by decide, by simp⟩
  | prime_pow p a hp ha =>
    intro hn hs
    have hpodd := (Nat.odd_pow_iff ha.ne').mp hn
    have hsum : Odd (∑ i ∈ Finset.range (a + 1), p ^ i) := by
      simpa only [sigma, Nat.sum_divisors_prime_pow hp] using hs
    obtain ⟨b, hb⟩ := (odd_geom p hpodd a).mp hsum
    exact ⟨p ^ b, hpodd.pow, by simp only [hb, pow_add, pow_two]⟩
  | coprime x y _ _ hxy ihx ihy =>
    intro hn hs
    rw [sigma_mul hxy] at hs
    obtain ⟨u, hu, hx⟩ := ihx (Nat.odd_mul.mp hn).1 (Nat.odd_mul.mp hs).1
    obtain ⟨v, hv, hy⟩ := ihy (Nat.odd_mul.mp hn).2 (Nat.odd_mul.mp hs).2
    exact ⟨u * v, hu.mul hv, by rw [hx, hy, mul_pow]⟩

private theorem even_two_pow_mul {n : ℕ} (hn : 0 < n) (he : Even n) :
    ∃ a v : ℕ, 0 < a ∧ Odd v ∧ n = 2 ^ a * v := by
  obtain ⟨a, v, hv, h⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  refine ⟨a, v, ?_, hv, h⟩
  by_contra! ha
  have hnv : n = v := by simpa [show a = 0 by omega] using h
  exact Nat.not_even_iff_odd.mpr hv (hnv ▸ he)

private theorem sigma_two_pow_mul {a v : ℕ} (hv : Odd v) :
    sigma (2 ^ a * v) = (2 ^ (a + 1) - 1) * sigma v := by
  have hc := (Nat.prime_two.coprime_iff_not_dvd.mpr hv.not_two_dvd_nat).pow_left a
  rw [sigma_mul hc, sigma_two_pow]

private theorem odd_part_square {n : ℕ} (hn : 0 < n) (he : Even n)
    (hs : Odd (sigma n)) : ∃ a u : ℕ, 0 < a ∧ Odd u ∧ n = 2 ^ a * u ^ 2 := by
  obtain ⟨a, v, ha, hv, h⟩ := even_two_pow_mul hn he
  rw [h, sigma_two_pow_mul hv] at hs
  obtain ⟨u, hu, huv⟩ := odd_square_of_odd_sigma v hv (Nat.odd_mul.mp hs).2
  exact ⟨a, u, ha, hu, h.trans (congrArg (fun t => 2 ^ a * t) huv)⟩

private theorem not_both_even {m k : ℕ} (hm : 0 < m) (hkpos : 0 < k)
    (hsm : sigma m = k) (hsk : sigma k = k + m) (hme : Even m) (hke : Even k) :
    False := by
  obtain ⟨a, v, ha, hv, hmform⟩ := even_two_pow_mul hm hme
  let q : ℕ := 2 ^ (a + 1) - 1
  have hqform : q + 1 = 2 * 2 ^ a := by
    dsimp [q]
    rw [pow_succ']
    have : 1 ≤ (2 : ℕ) ^ a := Nat.one_le_two_pow
    omega
  have hpow : 2 ≤ (2 : ℕ) ^ a := by
    cases a with
    | zero => omega
    | succ a =>
      rw [pow_succ']
      have : 1 ≤ (2 : ℕ) ^ a := Nat.one_le_two_pow
      omega
  have hq : 2 < q := by omega
  have hqodd : Odd q := by rw [Nat.odd_iff]; omega
  have hkform : k = q * sigma v := by
    rw [← hsm, hmform, sigma_two_pow_mul hv]
  have hsev : Even (sigma v) := by
    rw [← Nat.not_odd_iff_even]
    intro hs
    exact (Nat.not_odd_iff_even.mpr hke) (hkform.symm ▸ hqodd.mul hs)
  obtain ⟨t, ht⟩ := hsev
  have hs : sigma v = 2 * t := by omega
  rw [hs] at hkform
  have htpos : 0 < t := by
    by_contra! h
    have : t = 0 := by omega
    simp [this] at hkform
    omega
  have hlt : 2 * t < q * t := Nat.mul_lt_mul_of_pos_right hq htpos
  have hkform' : k = 2 * (q * t) := by rw [hkform]; ring
  have hdiv1 : q * t ∈ k.properDivisors := Nat.mem_properDivisors.mpr
    ⟨⟨2, by rw [hkform']; exact Nat.mul_comm _ _⟩, by omega⟩
  have hdiv2 : 2 * t ∈ k.properDivisors := Nat.mem_properDivisors.mpr
    ⟨⟨q, by rw [hkform]; exact Nat.mul_comm _ _⟩, by omega⟩
  have hsub : ({q * t, 2 * t} : Finset ℕ) ⊆ k.properDivisors := by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact hdiv1
    · obtain rfl := Finset.mem_singleton.mp hd
      exact hdiv2
  have hsum := Finset.sum_le_sum_of_subset (f := fun d : ℕ => d) hsub
  rw [Finset.sum_pair hlt.ne'] at hsum
  have hlow : q * t + 2 * t ≤ m := by
    have h := sigma_eq_sum_proper k
    omega
  have hvpos : 0 < v := by
    have h := Nat.odd_iff.mp hv
    omega
  have hhigh : m ≤ q * t + t := calc
    m = 2 ^ a * v := hmform
    _ ≤ 2 ^ a * (2 * t) := Nat.mul_le_mul_left _ (hs ▸ le_sigma hvpos)
    _ = (q + 1) * t := by rw [hqform]; ring
    _ = q * t + t := by ring
  omega

private theorem odd_square_mod_four {v : ℕ} (hv : Odd v) : v ^ 2 % 4 = 1 := by
  have h := Nat.odd_iff.mp hv
  have hvmod : v % 4 = 1 ∨ v % 4 = 3 := by omega
  rw [pow_two, Nat.mul_mod]
  rcases hvmod with h₁ | h₃
  · simp [h₁]
  · simp [h₃]

def H1 : Prop :=
  ∀ a u m : ℕ, 0 < a → 1 < u → Odd u → 2 ≤ m → Odd m → ¬ m.Prime →
    sigma m = 2 ^ a * u ^ 2 → sigma (2 ^ a * u ^ 2) ≠ 2 ^ a * u ^ 2 + m

def H2 : Prop :=
  ∀ u : ℕ, 1 < u → Odd u → Odd (sigma (u ^ 2)) →
    sigma (sigma (u ^ 2)) ≠ sigma (u ^ 2) + u ^ 2

def H3 : Prop :=
  ∀ a u v : ℕ, 0 < a → 1 < u → Odd u → Odd v →
    sigma (2 ^ a * u ^ 2) = v ^ 2 → sigma (v ^ 2) ≠ v ^ 2 + 2 ^ a * u ^ 2

theorem main : H1 → H2 → H3 → OMA.R_oeis_a379724_R1.H2 := by
  intro h1 h2 h3 k hk hmp hsm
  let m := sigma k - k
  change ¬ m.Prime at hmp
  change sigma m = k at hsm
  have hkpos : 0 < k := by omega
  have hsk : sigma k = k + m := by
    have := le_sigma hkpos
    dsimp [m]
    omega
  have hm : 2 ≤ m := by
    by_contra! h
    have hsmall : m = 0 ∨ m = 1 := by omega
    rcases hsmall with h₀ | h₁
    · have hs₀ : sigma 0 = 0 := by simp [sigma]
      rw [h₀, hs₀] at hsm
      omega
    · have hs₁ : sigma 1 = 1 := by simp [sigma]
      rw [h₁, hs₁] at hsm
      omega
  rcases Nat.even_or_odd k with hke | hko
  · have hmo : Odd m := Nat.not_even_iff_odd.mp
      (fun hme => not_both_even (by omega) hkpos hsm hsk hme hke)
    have hso : Odd (sigma k) := hsk.symm ▸ Nat.odd_add'.mpr (iff_of_true hmo hke)
    obtain ⟨a, u, ha, hu, hkform⟩ := odd_part_square hkpos hke hso
    have hu_gt : 1 < u := by
      by_contra! h
      have hu1 : u = 1 := by have := Nat.odd_iff.mp hu; omega
      have hk2 : k = 2 ^ a := by simpa [hu1] using hkform
      have hσ2 : sigma k = 2 * 2 ^ a - 1 := by rw [hk2, sigma_two_pow, pow_succ']
      apply hmp
      apply Nat.sum_properDivisors_eq_one_iff_prime.mp
      have := sigma_eq_sum_proper m
      omega
    exact h1 a u m ha hu_gt hu hm hmo hmp (hsm.trans hkform)
      (by simpa only [← hkform] using hsk)
  · rcases Nat.even_or_odd m with hme | hmo
    · have hso : Odd (sigma k) := hsk.symm ▸ Nat.odd_add.mpr (iff_of_true hko hme)
      obtain ⟨v, hv, hkform⟩ := odd_square_of_odd_sigma k hko hso
      obtain ⟨a, u, ha, hu, hmform⟩ :=
        odd_part_square (by omega) hme (hsm.symm ▸ hko)
      have hu_gt : 1 < u := by
        by_contra! h
        have hu1 : u = 1 := by have := Nat.odd_iff.mp hu; omega
        have hm2 : m = 2 ^ a := by simpa [hu1] using hmform
        obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
        have hpow : (2 : ℕ) ^ (b.succ + 1) = 4 * 2 ^ b := by
          rw [show b.succ + 1 = b + 2 by omega, pow_add]
          ring
        have hs2 : k = 4 * 2 ^ b - 1 := by rw [← hsm, hm2, sigma_two_pow, hpow]
        have hmod : k % 4 = 1 := hkform.symm ▸ odd_square_mod_four hv
        have : 1 ≤ (2 : ℕ) ^ b := Nat.one_le_two_pow
        omega
      exact h3 a u v ha hu_gt hu hv
        (by simpa only [← hmform, ← hkform] using hsm)
        (by simpa only [← hmform, ← hkform] using hsk)
    · obtain ⟨u, hu, hmform⟩ := odd_square_of_odd_sigma m hmo (hsm.symm ▸ hko)
      have hu_gt : 1 < u := by
        by_contra! h
        have hu1 : u = 1 := by have := Nat.odd_iff.mp hu; omega
        simp [hu1] at hmform
        omega
      exact h2 u hu_gt hu
        (by simpa only [← hmform, hsm] using hko)
        (by simpa only [← hmform, hsm] using hsk)

end OMA.R_oeis_a379724_R1_H2_R1
