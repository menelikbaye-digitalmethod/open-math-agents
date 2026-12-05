import OMAReductions.R_Erdos375_erdos_375_variants_bounded_gap_R1

-- Step Erdos375.erdos_375.variants.bounded_gap.R1.H2: hypothesis H2 of reduction Erdos375.erdos_375.variants.bounded_gap.R1
-- Credit: @loremcdmx
-- H2 := ∀ c : ℝ, 0 < c → ∀ᶠ k : ℕ in atTop,   ((k + 1).primesBelow.card : ℝ) < c * k

/-! Chebyshev’s estimate implies that the count of primes is sublinear. -/

open Filter Real

theorem OMA.solution : OMA.R_Erdos375_erdos_375_variants_bounded_gap_R1.H2 := by
  intro c hc
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hcast.eventually (Chebyshev.eventually_primeCounting_le (ε := 1) one_pos),
    (tendsto_log_atTop.comp hcast).eventually_gt_atTop ((log 4 + 1) / c),
    hcast.eventually (eventually_gt_atTop (1 : ℝ))] with k hcount hlarge hk
  rw [Nat.primesBelow_card_eq_primeCounting', ← Nat.primeCounting_eq_primeCounting'_succ]
  rw [Nat.floor_natCast] at hcount
  refine hcount.trans_lt ((div_lt_iff₀ (log_pos hk)).mpr ?_)
  change (log 4 + 1) / c < log (k : ℝ) at hlarge
  nlinarith [mul_lt_mul_of_pos_right ((div_lt_iff₀ hc).mp hlarge) (zero_lt_one.trans hk)]
