import OMAReductions.R_Erdos142_erdos_142_variants_lower_R7_H1_R1_H1_R1
import Mathlib

/-!
# A scale t between the two thresholds for M = 2^(2^j)

Step H2 of reduction R7.H1.R1.H1.R1 of Erdős 142 (reduction by @bennybuoy): for every D and T,
eventually in j, with M = 2^(2^j) there is t ≥ T with exp(t^D) ≤ M and (log M)^3 ≤ exp t.
Elementary.

Proof. take t = 3j. Then (log M)^3 = (2^j log 2)^3 ≤ (e^j)^3 = exp t, and (3j)^D ≤ 2^(j-1) ≤ 2^j
log 2 = log M for large j since a polynomial is eventually at most 2^m (lemma gen, from m^D / 2^m
→ 0).
-/

/-- A polynomial in `m` is eventually at most `2 ^ m`. -/
theorem OMAGen.gen (a b C : ℕ) : ∃ m₀ : ℕ, ∀ m ≥ m₀, (a * m + b) ^ C ≤ 2 ^ m := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt C (one_lt_two : (1 : ℝ) < 2)
  have hpos : (0 : ℝ) < 1 / ((a : ℝ) + b + 1) ^ C := by positivity
  obtain ⟨m₁, hm₁⟩ := Filter.eventually_atTop.mp (h.eventually (gt_mem_nhds hpos))
  refine ⟨max m₁ 1, fun m hm => ?_⟩
  have h1 := hm₁ m (le_trans (le_max_left _ _) hm)
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
  have h2 : (a * m + b) ^ C ≤ ((a + b + 1) * m) ^ C := Nat.pow_le_pow_left (by nlinarith) C
  have h3 : ((((a : ℝ) + b + 1) * m) ^ C : ℝ) ≤ 2 ^ m := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h1
    rw [mul_pow]
    linarith
  exact h2.trans (by exact_mod_cast h3)

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R7_H1_R1_H1_R1.H2 := by
  intro D T
  obtain ⟨m₀, hm₀⟩ := OMAGen.gen 3 3 D
  filter_upwards [Filter.eventually_ge_atTop (m₀ + 1),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (Filter.eventually_ge_atTop T)] with j hj hT
  intro M
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2' : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hM : Real.log (M : ℝ) = (2 : ℝ) ^ j * Real.log 2 := by
    show Real.log (((2 ^ (2 ^ j : ℕ) : ℕ) : ℝ)) = _
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    ring
  have hMpos : (0 : ℝ) < (M : ℝ) := by
    show (0 : ℝ) < ((2 ^ (2 ^ j : ℕ) : ℕ) : ℝ)
    positivity
  have h2j : (0 : ℝ) < 2 ^ (j - 1) := by positivity
  refine ⟨3 * j, by linarith, ?_, ?_⟩
  · have h1 := hm₀ (j - 1) (by omega)
    have h2 : 3 * (j - 1) + 3 = 3 * j := by omega
    rw [h2] at h1
    have h3 : ((3 : ℝ) * j) ^ D ≤ 2 ^ (j - 1) := by exact_mod_cast h1
    have h4 : (2 : ℝ) ^ j = 2 * 2 ^ (j - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have h5 : ((3 : ℝ) * j) ^ D ≤ Real.log (M : ℝ) := by
      rw [hM, h4]
      nlinarith
    calc Real.exp (((3 : ℝ) * j) ^ D) ≤ Real.exp (Real.log (M : ℝ)) := Real.exp_le_exp.mpr h5
      _ = M := Real.exp_log hMpos
  · rw [hM]
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h1 : (2 : ℝ) ^ j ≤ Real.exp j := by
      calc (2 : ℝ) ^ j ≤ Real.exp 1 ^ j := pow_le_pow_left₀ (by norm_num) he j
        _ = Real.exp j := by rw [← Real.exp_nat_mul, mul_one]
    have h0 : (0 : ℝ) ≤ 2 ^ j * Real.log 2 := mul_nonneg (by positivity) (by linarith)
    calc ((2 : ℝ) ^ j * Real.log 2) ^ 3 ≤ Real.exp j ^ 3 :=
          pow_le_pow_left₀ h0 ((mul_le_of_le_one_right (by positivity) hlog2').trans h1) 3
      _ = Real.exp (3 * j) := by rw [← Real.exp_nat_mul]; norm_num
