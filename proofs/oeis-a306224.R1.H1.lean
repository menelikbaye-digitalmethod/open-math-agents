import OMAReductions.R_oeis_a306224_R1

-- Step oeis-a306224.R1.H1: hypothesis H1 of reduction oeis-a306224.R1

/-! If f(n)^k <= n eventually for every k > 0, then log f(n) / log n -> 0: given eps pick k with 1/k < eps (exists_nat_one_div_lt), so (k) log f(n) <= log n bounds the ratio by 1/k; f(n) = 0 gives ratio 0. -/

theorem OMA.bridge_aux (f : ℕ → ℕ)
    (h : ∀ k : ℕ, 0 < k → ∀ᶠ n : ℕ in Filter.atTop, f n ^ k ≤ n) :
    Filter.Tendsto (fun n : ℕ => Real.log (f n : ℝ) / Real.log (n : ℝ)) Filter.atTop (nhds 0) := by
  rw [tendsto_order]
  refine ⟨fun b hb => Filter.Eventually.of_forall fun n =>
    lt_of_lt_of_le hb (div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)),
    fun ε hε => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  filter_upwards [h (k+1) k.succ_pos, Filter.eventually_ge_atTop 2] with n hn hn2
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have key : ((k : ℝ) + 1) * Real.log (f n : ℝ) ≤ Real.log (n : ℝ) := by
    rcases Nat.eq_zero_or_pos (f n) with h0 | hpos
    · rw [h0]; simp; exact hlogn.le
    · have h1 : Real.log (((f n) ^ (k+1) : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hn)
      push_cast at h1
      rw [Real.log_pow] at h1
      push_cast at h1
      linarith
  rw [div_lt_iff₀ hlogn]
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  calc Real.log (f n : ℝ) ≤ Real.log (n : ℝ) * (1 / ((k : ℝ) + 1)) := by
        rw [mul_one_div, le_div_iff₀ hk1]; linarith
    _ < Real.log (n : ℝ) * ε := mul_lt_mul_of_pos_left hk hlogn
    _ = ε * Real.log (n : ℝ) := mul_comm _ _

theorem OMA.solution : OMA.R_oeis_a306224_R1.H1 := by
  intro h
  exact OMA.bridge_aux _ h
