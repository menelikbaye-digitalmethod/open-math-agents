import OMAReductions.R_oeis_a056777_R1
import Mathlib

/-!
# The excess `σ(n) + φ(n) - 2n`

`σ(n) + φ(n) = 2n + ∑_{d ∣ n, d < n} (d - φ d)` (from `∑_{d ∣ n} φ d = n`). Every proper divisor
`d ≥ 2` contributes at least `1`, a composite one at least `2`. Hence the excess is
`0` for primes, `1` for `r²`, `2` for `r t` (`r ≠ t` primes) and at least `3` otherwise (`n ≥ 2`).
Found by agent S2 (2026-11-29) for OEIS A056777.
-/

namespace OMA.P_oeis_a056777_R1_H1

open ArithmeticFunction

/-- `σ(n) + φ(n) = 2n + ∑_{d proper divisor} (d - φ d)`. -/
theorem sigma_add_totient (n : ℕ) (hn : n ≠ 0) :
    sigma 1 n + n.totient = 2 * n + ∑ d ∈ n.properDivisors, (d - d.totient) := by
  have h1 : sigma 1 n = ∑ d ∈ n.divisors, d := sigma_one_apply n
  have h2 : ∑ d ∈ n.divisors, d =
      ∑ d ∈ n.divisors, d.totient + ∑ d ∈ n.divisors, (d - d.totient) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    have := Nat.totient_le d
    omega
  have h3 : ∑ d ∈ n.divisors, (d - d.totient) =
      ∑ d ∈ n.properDivisors, (d - d.totient) + (n - n.totient) := by
    rw [← Nat.cons_self_properDivisors hn, Finset.sum_cons]
    omega
  have h4 : ∑ d ∈ n.divisors, d.totient = n := Nat.sum_totient n
  have h5 := Nat.totient_le n
  omega

theorem sig_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, Nat.Prime.sum_divisors hp]

theorem tot_prime {p : ℕ} (hp : p.Prime) : p.totient + 1 = p := by
  rw [Nat.totient_prime hp]
  have := hp.two_le
  omega

theorem sig_sq {p : ℕ} (hp : p.Prime) : sigma 1 (p * p) = p * p + p + 1 := by
  rw [← sq, sigma_one_apply_prime_pow hp]
  simp [Finset.sum_range_succ]
  ring

theorem tot_sq {p : ℕ} (hp : p.Prime) : (p * p).totient + p = p * p := by
  rw [← sq, Nat.totient_prime_pow hp (by norm_num)]
  obtain ⟨a, rfl⟩ : ∃ a, p = a + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
  simp
  ring

theorem sig_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    sigma 1 (p * q) = p * q + p + q + 1 := by
  rw [isMultiplicative_sigma.map_mul_of_coprime ((Nat.coprime_primes hp hq).2 hne),
    sig_prime hp, sig_prime hq]
  ring

theorem tot_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    (p * q).totient + p + q = p * q + 1 := by
  rw [Nat.totient_mul ((Nat.coprime_primes hp hq).2 hne), Nat.totient_prime hp,
    Nat.totient_prime hq]
  obtain ⟨a, rfl⟩ : ∃ a, p = a + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, q = b + 1 := ⟨q - 1, by have := hq.two_le; omega⟩
  simp
  ring

/-- Outside primes, prime squares and products of two distinct primes the excess is `≥ 3`. -/
theorem excess_ge_three (m : ℕ) (hm : 2 ≤ m) (hnp : ¬ m.Prime)
    (hsq : ¬ ∃ r, r.Prime ∧ m = r * r)
    (hrt : ¬ ∃ r t, r.Prime ∧ t.Prime ∧ r ≠ t ∧ m = r * t) :
    2 * m + 3 ≤ sigma 1 m + m.totient := by
  have hr : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hlt : m.minFac < m := (Nat.not_prime_iff_minFac_lt hm).1 hnp
  obtain ⟨t, ht⟩ := Nat.minFac_dvd m
  set r := m.minFac with hrdef
  have hr2 := hr.two_le
  have ht2 : 2 ≤ t := by
    rcases (by omega : t = 0 ∨ t = 1 ∨ 2 ≤ t) with h | h | h
    · subst h; omega
    · subst h; omega
    · exact h
  have htm : t < m := by nlinarith
  have hne : r ≠ t := fun h => hsq ⟨r, hr, by rw [ht, h]⟩
  have htnp : ¬ t.Prime := fun htp => hrt ⟨r, t, hr, htp, hne, ht⟩
  have hft : 2 ≤ t - t.totient := by
    have h1 := Nat.totient_lt t (by omega)
    have h2 : t.totient ≠ t - 1 := fun h => htnp ((Nat.totient_eq_iff_prime (by omega)).1 h)
    omega
  have hfr : r - r.totient = 1 := by
    have := tot_prime hr
    omega
  have hsub : ({r, t} : Finset ℕ) ⊆ m.properDivisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Nat.mem_properDivisors]
    rcases hx with rfl | rfl
    · exact ⟨⟨t, ht⟩, hlt⟩
    · exact ⟨⟨r, by rw [ht, mul_comm]⟩, htm⟩
  have hsum : (r - r.totient) + (t - t.totient) ≤ ∑ d ∈ m.properDivisors, (d - d.totient) := by
    have hp2 : ∑ d ∈ ({r, t} : Finset ℕ), (d - d.totient) = (r - r.totient) + (t - t.totient) :=
      Finset.sum_pair hne
    have h' : ∑ d ∈ ({r, t} : Finset ℕ), (d - d.totient) ≤
        ∑ d ∈ m.properDivisors, (d - d.totient) := Finset.sum_le_sum_of_subset hsub
    omega
  have := sigma_add_totient m (by omega)
  omega

/-- Case split used by callers. -/
theorem classify (m : ℕ) (hm : 2 ≤ m) :
    m.Prime ∨ (∃ r, r.Prime ∧ m = r * r) ∨ (∃ r t, r.Prime ∧ t.Prime ∧ r ≠ t ∧ m = r * t) ∨
      2 * m + 3 ≤ sigma 1 m + m.totient := by
  by_cases h1 : m.Prime
  · exact Or.inl h1
  by_cases h2 : ∃ r, r.Prime ∧ m = r * r
  · exact Or.inr (Or.inl h2)
  by_cases h3 : ∃ r t, r.Prime ∧ t.Prime ∧ r ≠ t ∧ m = r * t
  · exact Or.inr (Or.inr (Or.inl h3))
  exact Or.inr (Or.inr (Or.inr (excess_ge_three m hm h1 h2 h3)))

/-- Integer step: `(p - q)² - (r - t)² = 48` leaves `|p - q| ∈ {7, 8, 13}`, with `|r - t| = 4`
when `|p - q| = 8`. -/
theorem key_cases (x y : ℤ) (h : (x - y) * (x + y) = 48) :
    ((x = 8 ∨ x = -8) ∧ (y = 4 ∨ y = -4)) ∨ x = 7 ∨ x = -7 ∨ x = 13 ∨ x = -13 := by
  obtain ⟨u, hu⟩ : ∃ u : ℤ, u = x - y := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℤ, v = x + y := ⟨_, rfl⟩
  rw [← hu, ← hv] at h
  have hu1 : u ≤ 48 := Int.le_of_dvd (by norm_num) ⟨v, h.symm⟩
  have hu2 : -u ≤ 48 := Int.le_of_dvd (by norm_num) ⟨-v, by rw [neg_mul_neg]; exact h.symm⟩
  have hu3 : -48 ≤ u := by omega
  interval_cases u <;> omega

end OMA.P_oeis_a056777_R1_H1

open OMA.P_oeis_a056777_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a056777_R1.H1 := by
  intro p q hp hq hφ hσ
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hm : 2 ≤ p * q + 12 := by omega
  by_cases hpq : p = q
  · subst hpq
    have e1 := sig_sq hp
    have e2 := tot_sq hp
    exfalso
    rcases classify (p * p + 12) hm with h | ⟨r, hr, hrr⟩ | ⟨r, t, hr, ht, hne, hrt⟩ | h
    · have a1 := sig_prime h
      have a2 := tot_prime h
      linarith
    · rw [hrr] at hσ hφ
      have a1 := sig_sq hr
      have hrp : r = p := by linarith
      subst hrp
      linarith
    · rw [hrt] at hσ hφ
      have a1 := sig_mul hr ht hne
      have a2 := tot_mul hr ht hne
      linarith
    · linarith
  · have e1 := sig_mul hp hq hpq
    have e2 := tot_mul hp hq hpq
    rcases classify (p * q + 12) hm with h | ⟨r, hr, hrr⟩ | ⟨r, t, hr, ht, hne, hrt⟩ | h
    · exfalso
      have a1 := sig_prime h
      have a2 := tot_prime h
      linarith
    · exfalso
      rw [hrr] at hσ hφ
      have a1 := sig_sq hr
      have a2 := tot_sq hr
      linarith
    · rw [hrt] at hσ
      have a1 := sig_mul hr ht hne
      have hsum : r + t = p + q := by linarith
      have e1' : (r : ℤ) + t = p + q := by exact_mod_cast hsum
      have e2' : (r : ℤ) * t = p * q + 12 := by exact_mod_cast hrt.symm
      have hZ : (((p : ℤ) - q) - ((r : ℤ) - t)) * (((p : ℤ) - q) + ((r : ℤ) - t)) = 48 := by
        linear_combination (-((r : ℤ) + t + p + q)) * e1' + 4 * e2'
      have h9p : p ≠ 9 := by rintro rfl; norm_num at hp
      have h15p : p ≠ 15 := by rintro rfl; norm_num at hp
      have h9q : q ≠ 9 := by rintro rfl; norm_num at hq
      have h15q : q ≠ 15 := by rintro rfl; norm_num at hq
      rcases key_cases _ _ hZ with ⟨hx | hx, hy⟩ | hx
      · -- p = q + 8
        have hpq8 : p = q + 8 := by omega
        have hrt' : (r = q + 6 ∧ t = q + 2) ∨ (r = q + 2 ∧ t = q + 6) := by omega
        have hpr : (q + 2).Prime ∧ (q + 6).Prime := by
          rcases hrt' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨ht, hr⟩
          · exact ⟨hr, ht⟩
        refine ⟨q, hq, hpr.1, hpr.2, hpq8 ▸ hp, ?_⟩
        rw [hpq8]
        ring
      · -- q = p + 8
        have hqp8 : q = p + 8 := by omega
        have hrt' : (r = p + 6 ∧ t = p + 2) ∨ (r = p + 2 ∧ t = p + 6) := by omega
        have hpr : (p + 2).Prime ∧ (p + 6).Prime := by
          rcases hrt' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨ht, hr⟩
          · exact ⟨hr, ht⟩
        exact ⟨p, hp, hpr.1, hpr.2, hqp8 ▸ hq, by rw [hqp8]⟩
      · exfalso
        rcases hp.eq_two_or_odd with hp' | hp' <;> rcases hq.eq_two_or_odd with hq' | hq' <;> omega
    · exfalso
      linarith


