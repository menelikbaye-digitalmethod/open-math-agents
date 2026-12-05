import OMAReductions.R_Erdos893_erdos_893_R1
import Mathlib

open Filter

theorem OMA.solution : OMA.R_Erdos893_erdos_893_R1.H1 := by
  intro h
  have hτ : ∀ k, 1 ≤ k → ArithmeticFunction.sigma 0 (2 ^ k - 1) =
      ∏ p ∈ (2 ^ k - 1).primeFactors, ((2 ^ k - 1).factorization p + 1) := by
    intro k hk
    rw [ArithmeticFunction.sigma_zero_apply, Nat.card_divisors]
    have := Nat.one_lt_two_pow (n := k) (by omega)
    omega
  have hf : ∀ n, Erdos893.f n = ∑ k ∈ Finset.Icc 1 n,
      ∏ p ∈ (2 ^ k - 1).primeFactors, ((2 ^ k - 1).factorization p + 1) := by
    intro n
    unfold Erdos893.f
    exact Finset.sum_congr rfl (fun k hk => hτ k (Finset.mem_Icc.mp hk).1)
  have hsplit : ∀ n, Erdos893.f (2 * n) = Erdos893.f n + ∑ k ∈ Finset.Icc (n + 1) (2 * n),
      ∏ p ∈ (2 ^ k - 1).primeFactors, ((2 ^ k - 1).factorization p + 1) := by
    intro n
    rw [hf, hf]
    rw [show Finset.Icc (n + 1) (2 * n) = Finset.Ioc n (2 * n) by ext x; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega,
      show Finset.Icc 1 (2 * n) = Finset.Ioc 0 (2 * n) by ext x; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega,
      show Finset.Icc 1 n = Finset.Ioc 0 n by ext x; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega]
    rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le n) (by omega : n ≤ 2 * n)]
  have hpos : ∀ n, 1 ≤ n → 1 ≤ Erdos893.f n := by
    intro n hn
    unfold Erdos893.f
    have h1 : (1 : ℕ) ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
    have := Finset.single_le_sum (f := fun k => ArithmeticFunction.sigma 0 (2 ^ k - 1))
      (fun i _ => Nat.zero_le _) h1
    have h11 : ArithmeticFunction.sigma 0 (2 ^ 1 - 1) = 1 := by
      simp [ArithmeticFunction.sigma_zero_apply]
    try simp only at this
    rw [h11] at this
    exact this
  rw [Filter.tendsto_atTop]
  intro b
  obtain ⟨N₀, hN⟩ := h ⌈b⌉₊
  rw [Filter.eventually_atTop]
  refine ⟨max N₀ 1, fun n hn => ?_⟩
  have hn0 : N₀ ≤ n := le_of_max_le_left hn
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hM := hN n hn0
  rw [← hf n] at hM
  have key : ⌈b⌉₊ * Erdos893.f n ≤ Erdos893.f (2 * n) := by
    rw [hsplit n]; exact le_add_left hM
  have hfpR : (0 : ℝ) < Erdos893.f n := by exact_mod_cast hpos n hn1
  rw [le_div_iff₀ hfpR]
  have hb : b ≤ (⌈b⌉₊ : ℝ) := Nat.le_ceil b
  have key' : ((⌈b⌉₊ : ℕ) : ℝ) * Erdos893.f n ≤ Erdos893.f (2 * n) := by exact_mod_cast key
  nlinarith [hfpR]
