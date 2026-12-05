import OMAReductions.R_HyperperfectNumber_minoli_bear_hyperperfect_conjecture_R2

/-!
# Finite witnesses for the Minoli–Bear conjecture

Reduction by @dogaozden. The five witnesses beyond the existing Formal Conjectures
examples come from Daniel Minoli, *Structural Issues for Hyperperfect Numbers*,
Fibonacci Quarterly 19 (1981), Table 1, p. 8.
https://www.fq.math.ca/Scanned/19-1/minoli.pdf
-/

open HyperperfectNumber ArithmeticFunction
open scoped ArithmeticFunction.sigma

private theorem hyperperfect_of_prime_power_mul {k p e q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hc : (p ^ e).Coprime q)
    (hk : 0 < k) (hn : 1 < p ^ e * q)
    (h : p ^ e * q = 1 + k * ((∑ i ∈ Finset.range (e + 1), p ^ i) * (1 + q) - p ^ e * q - 1)) :
    IsHyperperfect k (p ^ e * q) := by
  have hqsum : σ 1 q = 1 + q := by
    rw [sigma_one_apply, hq.divisors]
    simp [hq.ne_one.symm]
  have hs : σ 1 (p ^ e * q) = (∑ i ∈ Finset.range (e + 1), p ^ i) * (1 + q) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hc, sigma_one_apply_prime_pow hp, hqsum]
  have hproper : (∑ d ∈ (p ^ e * q).properDivisors, d) =
      (∑ i ∈ Finset.range (e + 1), p ^ i) * (1 + q) - p ^ e * q := by
    rw [← hs, sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self, Nat.add_sub_cancel]
  exact ⟨hk, hn, hproper.symm ▸ h⟩

theorem OMA.solution : OMA.R_HyperperfectNumber_minoli_bear_hyperperfect_conjecture_R2.H1 := by
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨6, isHyperperfect_small_examples.1⟩
  · exact ⟨21, isHyperperfect_small_examples.2.2.1⟩
  · exact ⟨325, isHyperperfect_small_examples.2.2.2⟩
  · refine ⟨301, hyperperfect_of_prime_power_mul (p := 7) (e := 1) (q := 43)
      (by decide) (by decide) (by decide) (by decide) (by decide) ?_⟩
    norm_num [Finset.sum_range_succ]
  · refine ⟨10693, hyperperfect_of_prime_power_mul (p := 17) (e := 2) (q := 37)
      (by decide) (by decide) (by decide) (by decide) (by decide) ?_⟩
    norm_num [Finset.sum_range_succ]
  · refine ⟨697, hyperperfect_of_prime_power_mul (p := 17) (e := 1) (q := 41)
      (by decide) (by decide) (by decide) (by decide) (by decide) ?_⟩
    norm_num [Finset.sum_range_succ]
  · refine ⟨1333, hyperperfect_of_prime_power_mul (p := 31) (e := 1) (q := 43)
      (by decide) (by decide) (by decide) (by decide) (by decide) ?_⟩
    norm_num [Finset.sum_range_succ]
  · refine ⟨3901, hyperperfect_of_prime_power_mul (p := 47) (e := 1) (q := 83)
      (by decide) (by decide) (by decide) (by decide) (by decide) ?_⟩
    norm_num [Finset.sum_range_succ]
