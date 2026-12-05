import OMAStatements.S_mse_4191460
import Mathlib

open OMA.S_mse_4191460

open scoped ArithmeticFunction.sigma in
theorem OMA.solution : type_of% @OMA.S_mse_4191460.main := by
  intro p k m hp hp5
  have hq : (5 : ℚ) ≤ p := by exact_mod_cast hp5
  have hpos : (0 : ℚ) < (p : ℚ) ^ k := by positivity
  have hsig : (σ 1 (p ^ k) : ℚ) = ((p : ℚ) ^ (k + 1) - 1) / ((p : ℚ) - 1) := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
    push_cast
    rw [geom_sum_eq (by intro h; rw [h] at hq; norm_num at hq)]
  have h1 : abundancy (p ^ k) < 5 / 4 := by
    unfold abundancy
    rw [hsig]
    push_cast
    rw [div_div, div_lt_iff₀ (by nlinarith)]
    rw [pow_succ]
    nlinarith
  refine ⟨h1, fun hcop hm hperf => ?_⟩
  have hmul : σ 1 (p ^ k * m ^ 2) = σ 1 (p ^ k) * σ 1 (m ^ 2) :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (Nat.Coprime.pow k 2 hcop)
  rw [hmul] at hperf
  have hA : (0 : ℚ) < σ 1 (p ^ k) := by
    have : 0 < σ 1 (p ^ k) := ArithmeticFunction.sigma_pos 1 _ (by positivity)
    exact_mod_cast this
  have hM : (0 : ℚ) < ((m ^ 2 : ℕ) : ℚ) := by positivity
  have hperf' : (σ 1 (p ^ k) : ℚ) * σ 1 (m ^ 2) = 2 * ((p ^ k : ℕ) : ℚ) * ((m ^ 2 : ℕ) : ℚ) := by
    have := congrArg (fun x : ℕ => (x : ℚ)) hperf
    push_cast at this ⊢
    linarith
  unfold abundancy at h1 ⊢
  rw [div_lt_iff₀ (by exact_mod_cast hpos)] at h1
  rw [lt_div_iff₀ hM]
  push_cast at h1 hperf' hM ⊢
  nlinarith
