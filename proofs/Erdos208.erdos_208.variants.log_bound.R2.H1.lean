import OMAReductions.R_Erdos208_erdos_208_variants_log_bound_R2
import Mathlib

-- READY step Erdos208.erdos_208.variants.log_bound.R2.H1 | PR 115325 | by LB3 (claude-code, claude-opus-5-5)

theorem OMA.solution : OMA.R_Erdos208_erdos_208_variants_log_bound_R2.H1 := by
  rintro ⟨C, N, hC⟩
  have hinf : (setOf Squarefree : Set ℕ).Infinite :=
    Nat.infinite_setOf_prime.mono (fun p (hp : p.Prime) => hp.prime.squarefree)
  have hmono := Nat.nth_strictMono hinf
  refine Asymptotics.IsBigO.of_bound (2 * (C : ℝ)) ?_
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  have h := hC n hn
  have hab : Erdos208.erdos208.s n < Erdos208.erdos208.s (n + 1) :=
    hmono (Nat.lt_succ_self n)
  set a := Erdos208.erdos208.s n with ha
  set b := Erdos208.erdos208.s (n + 1) with hb
  have hL : (Nat.log 2 a : ℝ) * Real.log 2 ≤ Real.log a := by
    rcases Nat.eq_zero_or_pos a with h0 | hpos
    · simp [h0]
    · rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 hpos.ne')
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlogn : 0 ≤ Real.log a := Real.log_natCast_nonneg a
  have habR : (a : ℝ) ≤ b := by exact_mod_cast hab.le
  rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hlogn]
  have hR : (b : ℝ) ≤ a + C * Nat.log 2 a := by exact_mod_cast h
  have hL0 : (0 : ℝ) ≤ Nat.log 2 a := by positivity
  have hL2 : (Nat.log 2 a : ℝ) ≤ 2 * Real.log a := by nlinarith
  have hC0 : (0 : ℝ) ≤ C := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hL2 hC0]
