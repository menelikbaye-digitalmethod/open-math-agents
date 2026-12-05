import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H2_R2
import Mathlib

-- Cube case: if one endpoint is p^3 and the other has at least five prime factors
-- (with multiplicity), the divisor-sum jump forces sigma(n) - n = p^2 + p + 1 at the
-- many-factor endpoint n, while n/minFac(n) >= n^(4/5) is a proper divisor; this bounds p,
-- and the few remaining small p are checked directly. The totient equation is not needed.

open scoped ArithmeticFunction.sigma

namespace A56777Cube

theorem key {n s : ℕ} (hn : 5 ≤ n.primeFactorsList.length) (hσ : σ 1 n ≤ n + s) :
    n ^ 4 < (s + 1) ^ 5 := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hn1 : n ≠ 1 := by rintro rfl; simp at hn
  set q := n.minFac with hqdef
  have hq : q.Prime := Nat.minFac_prime hn1
  have hq2 := hq.two_le
  have hqle : ∀ x ∈ n.primeFactorsList, q ≤ x := by
    intro x hx
    exact Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hx).two_le
      (Nat.dvd_of_mem_primeFactorsList hx)
  have hq5 : q ^ 5 ≤ n := by
    calc q ^ 5 ≤ q ^ n.primeFactorsList.length := Nat.pow_le_pow_right hq.pos hn
      _ ≤ n.primeFactorsList.prod := List.pow_card_le_prod _ _ hqle
      _ = n := Nat.prod_primeFactorsList hn0
  have hqd : q ∣ n := Nat.minFac_dvd n
  have hdq : n / q < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn0) hq.one_lt
  have hsum : n + n / q ≤ σ 1 n := by
    rw [ArithmeticFunction.sigma_one_apply]
    calc n + n / q = ∑ d ∈ ({n, n / q} : Finset ℕ), d := by
          rw [Finset.sum_pair (by omega)]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Nat.mem_divisors.mpr ⟨dvd_rfl, hn0⟩
          · exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hqd, hn0⟩) (by intros; omega)
  have hds : n / q ≤ s := by omega
  have hlt : n < q * (s + 1) := by
    calc n < q * (n / q + 1) := Nat.lt_mul_div_succ n hq.pos
      _ ≤ q * (s + 1) := Nat.mul_le_mul_left _ (by omega)
  have h5 : n ^ 5 < q ^ 5 * (s + 1) ^ 5 := by
    rw [← mul_pow]; exact Nat.pow_lt_pow_left hlt (by norm_num)
  have h6 : n * n ^ 4 < n * (s + 1) ^ 5 := by
    calc n * n ^ 4 = n ^ 5 := by ring
      _ < q ^ 5 * (s + 1) ^ 5 := h5
      _ ≤ n * (s + 1) ^ 5 := Nat.mul_le_mul_right _ hq5
  exact Nat.lt_of_mul_lt_mul_left h6

theorem sigma_cube {p : ℕ} (hp : p.Prime) : σ 1 (p ^ 3) = p ^ 3 + (p ^ 2 + p + 1) := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  simp [Finset.sum_range_succ]
  ring

theorem big1 {p : ℕ} (hp : 5 ≤ p) : (p ^ 2 + p + 2) ^ 5 < (p ^ 3) ^ 4 := by
  have h1 : 25 * (p ^ 2 + p + 2) ≤ 32 * p ^ 2 := by nlinarith
  have h2 : (25 * (p ^ 2 + p + 2)) ^ 5 ≤ (32 * p ^ 2) ^ 5 := Nat.pow_le_pow_left h1 5
  have h3 : 25 ≤ p ^ 2 := by nlinarith
  have hp0 : 0 < p ^ 10 := by positivity
  have h4 : 32 ^ 5 * p ^ 10 < 25 ^ 5 * (p ^ 2 * p ^ 10) := by
    have : 32 ^ 5 * p ^ 10 < 25 ^ 5 * 25 * p ^ 10 := by
      apply Nat.mul_lt_mul_of_pos_right (by norm_num) hp0
    calc 32 ^ 5 * p ^ 10 < 25 ^ 5 * 25 * p ^ 10 := this
      _ ≤ 25 ^ 5 * (p ^ 2 * p ^ 10) := by
        rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h3)
  have h5 : 25 ^ 5 * (p ^ 2 + p + 2) ^ 5 < 25 ^ 5 * (p ^ 3) ^ 4 := by
    calc 25 ^ 5 * (p ^ 2 + p + 2) ^ 5 = (25 * (p ^ 2 + p + 2)) ^ 5 := by ring
      _ ≤ (32 * p ^ 2) ^ 5 := h2
      _ = 32 ^ 5 * p ^ 10 := by ring
      _ < 25 ^ 5 * (p ^ 2 * p ^ 10) := h4
      _ = 25 ^ 5 * (p ^ 3) ^ 4 := by ring
  exact Nat.lt_of_mul_lt_mul_left h5

theorem big2 {p : ℕ} (hp : 7 ≤ p) : 16 * (p ^ 2 + p + 2) ^ 5 < (p ^ 3) ^ 4 := by
  have h1 : 49 * (p ^ 2 + p + 2) ≤ 58 * p ^ 2 := by nlinarith
  have h2 : (49 * (p ^ 2 + p + 2)) ^ 5 ≤ (58 * p ^ 2) ^ 5 := Nat.pow_le_pow_left h1 5
  have h3 : 49 ≤ p ^ 2 := by nlinarith
  have hp0 : 0 < p ^ 10 := by positivity
  have h4 : 16 * 58 ^ 5 * p ^ 10 < 49 ^ 5 * (p ^ 2 * p ^ 10) := by
    have : 16 * 58 ^ 5 * p ^ 10 < 49 ^ 5 * 49 * p ^ 10 := by
      apply Nat.mul_lt_mul_of_pos_right (by norm_num) hp0
    calc 16 * 58 ^ 5 * p ^ 10 < 49 ^ 5 * 49 * p ^ 10 := this
      _ ≤ 49 ^ 5 * (p ^ 2 * p ^ 10) := by
        rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h3)
  have h5 : 49 ^ 5 * (16 * (p ^ 2 + p + 2) ^ 5) < 49 ^ 5 * (p ^ 3) ^ 4 := by
    calc 49 ^ 5 * (16 * (p ^ 2 + p + 2) ^ 5) = 16 * (49 * (p ^ 2 + p + 2)) ^ 5 := by ring
      _ ≤ 16 * (58 * p ^ 2) ^ 5 := Nat.mul_le_mul_left _ h2
      _ = 16 * 58 ^ 5 * p ^ 10 := by ring
      _ < 49 ^ 5 * (p ^ 2 * p ^ 10) := h4
      _ = 49 ^ 5 * (p ^ 3) ^ 4 := by ring
  exact Nat.lt_of_mul_lt_mul_left h5

end A56777Cube

open A56777Cube

theorem OMA.solution : OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H2_R2.H1 := by
  intro a b hab _hφ hσ h
  rcases h with ⟨p, hp, rfl, hb⟩ | ⟨p, hp, rfl, ha⟩
  · -- a = p^3, b = p^3 + 12 has at least five prime factors
    have hs : σ 1 b ≤ b + (p ^ 2 + p + 1) := by
      rw [hσ, sigma_cube hp]; omega
    have hk : b ^ 4 < (p ^ 2 + p + 2) ^ 5 := by simpa [add_assoc] using key hb hs
    have hp4 : p ≤ 4 := by
      by_contra hc
      have h1 := big1 (p := p) (by omega)
      have h2 : (p ^ 3) ^ 4 ≤ b ^ 4 := Nat.pow_le_pow_left (by omega) 4
      omega
    subst hab
    interval_cases p <;> norm_num at hk
  · -- b = p^3, a = p^3 - 12 has at least five prime factors
    have hs : σ 1 a ≤ a + (p ^ 2 + p + 1) := by
      have := sigma_cube hp
      omega
    have hk : a ^ 4 < (p ^ 2 + p + 2) ^ 5 := by simpa [add_assoc] using key ha hs
    have ha32 : 32 ≤ a := by
      have hn1 : a ≠ 1 := by rintro rfl; simp at ha
      have hn0 : a ≠ 0 := by rintro rfl; simp at ha
      have hq2 := (Nat.minFac_prime hn1).two_le
      have hqle : ∀ x ∈ a.primeFactorsList, 2 ≤ x := fun x hx =>
        (Nat.prime_of_mem_primeFactorsList hx).two_le
      calc 32 = 2 ^ 5 := by norm_num
        _ ≤ 2 ^ a.primeFactorsList.length := Nat.pow_le_pow_right (by norm_num) ha
        _ ≤ a.primeFactorsList.prod := List.pow_card_le_prod _ _ hqle
        _ = a := Nat.prod_primeFactorsList hn0
    have hp6 : p ≤ 6 := by
      by_contra hc
      have h1 := big2 (p := p) (by omega)
      have h2 : (p ^ 3) ^ 4 ≤ (2 * a) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      have h3 : (2 * a) ^ 4 = 16 * a ^ 4 := by ring
      omega
    interval_cases p
    · omega
    · omega
    · omega
    · omega
    · obtain rfl : a = 52 := by omega
      norm_num at hk
    · obtain rfl : a = 113 := by omega
      norm_num at hk
    · obtain rfl : a = 204 := by omega
      norm_num at hk
