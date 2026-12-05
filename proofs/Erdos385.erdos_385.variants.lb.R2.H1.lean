import OMAReductions.R_Erdos385_erdos_385_variants_lb_R2
import Mathlib

open Filter Asymptotics Topology

theorem OMA.solution : OMA.R_Erdos385_erdos_385_variants_lb_R2.H1 := by
  intro hcore
  refine ⟨fun n => max (1 - (((Erdos385.F n : ℕ) : ℝ) - n) / √(n : ℝ)) 0, ?_, ?_⟩
  · rw [show (1 : ℕ → ℝ) = fun _ => (1 : ℝ) from rfl, isLittleO_one_iff, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨j, hj⟩ := exists_nat_gt (1 / ε)
    have hj0 : (0:ℝ) < j := lt_trans (by positivity) hj
    have hj1 : 1 ≤ j := by
      have : 0 < j := by exact_mod_cast hj0
      omega
    have hjε : 1 / (j:ℝ) < ε := by
      rw [div_lt_iff₀ hj0]
      rw [div_lt_iff₀ hε] at hj
      linarith
    obtain ⟨N, hN⟩ := hcore j hj1
    refine ⟨max N 1, fun n hn => ?_⟩
    have hnN : N ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    obtain ⟨hFn, hsq⟩ := hN n hnN
    have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn1)
    have hcast : (((Erdos385.F n - n : ℕ)) : ℝ) = ((Erdos385.F n : ℕ) : ℝ) - n := by
      rw [Nat.cast_sub hFn]
    have hsqR : ((j:ℝ) - 1) ^ 2 * n ≤ (j:ℝ) ^ 2 * (((Erdos385.F n : ℕ) : ℝ) - n) ^ 2 := by
      have : (((j - 1 : ℕ) : ℝ)) ^ 2 * n ≤ (j:ℝ) ^ 2 * (((Erdos385.F n - n : ℕ)) : ℝ) ^ 2 := by
        exact_mod_cast hsq
      rwa [hcast, Nat.cast_sub hj1, Nat.cast_one] at this
    have hFnR : (n:ℝ) ≤ ((Erdos385.F n : ℕ) : ℝ) := by exact_mod_cast hFn
    have hroot : ((j:ℝ) - 1) * √(n : ℝ) ≤ (j:ℝ) * (((Erdos385.F n : ℕ) : ℝ) - n) := by
      have h0 : (0:ℝ) ≤ ((j:ℝ) - 1) * √(n : ℝ) := by
        have : (1:ℝ) ≤ j := by exact_mod_cast hj1
        exact mul_nonneg (by linarith) (Real.sqrt_nonneg _)
      have h1 : (0:ℝ) ≤ (j:ℝ) * (((Erdos385.F n : ℕ) : ℝ) - n) := by positivity
      apply (pow_le_pow_iff_left₀ h0 h1 (two_ne_zero)).1
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_pow]
      exact hsqR
    have hratio : 1 - (((Erdos385.F n : ℕ) : ℝ) - n) / √(n : ℝ) ≤ 1 / j := by
      have : 1 - 1 / (j:ℝ) ≤ (((Erdos385.F n : ℕ) : ℝ) - n) / √(n : ℝ) := by
        rw [le_div_iff₀ hs]
        have e : (1 - 1 / (j:ℝ)) * √(n : ℝ) = (((j:ℝ) - 1) * √(n : ℝ)) / j := by
          field_simp
        rw [e, div_le_iff₀ hj0]
        linarith
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_right _ _)]
    exact lt_of_le_of_lt (max_le (hratio) (by positivity)) hjε
  · intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
    have h1 : 1 - max (1 - (((Erdos385.F n : ℕ) : ℝ) - n) / √(n : ℝ)) 0 ≤
        (((Erdos385.F n : ℕ) : ℝ) - n) / √(n : ℝ) := by
      have := le_max_left (1 - (((Erdos385.F n : ℕ) : ℝ) - n) / √(n : ℝ)) 0
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hs.le
    rw [div_mul_cancel₀ _ hs.ne'] at h2
    linarith
