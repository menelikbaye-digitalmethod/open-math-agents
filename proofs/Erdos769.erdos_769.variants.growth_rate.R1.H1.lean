import OMAReductions.R_Erdos769_erdos_769_variants_growth_rate_R1

/-!
Applies metric completeness of `ℝ` (`cauchySeq_tendsto_of_complete`) to deduce existence of
the limit `γ = lim_{n → ∞} log c(n) / (n * log n)` from the explicit Cauchy bound.
-/

theorem OMA.solution : OMA.R_Erdos769_erdos_769_variants_growth_rate_R1.H1 := by
  rintro ⟨c, hcut, hcauchy⟩
  refine ⟨c, fun n hn => hcut n hn, ?_⟩
  have hcs : CauchySeq (fun n : ℕ => Real.log (c n : ℝ) / ((n : ℝ) * Real.log (n : ℝ))) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    set M : ℕ := Nat.ceil (1 / ε) + 1
    have hM1 : 1 ≤ M := by omega
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have h1M : 1 / (M : ℝ) < ε := by
      have h1 : 1 / ε < (M : ℝ) :=
        lt_of_le_of_lt (Nat.le_ceil (1 / ε)) (by exact_mod_cast Nat.lt_succ_self _)
      rw [div_lt_iff₀ hM_pos]
      have h2' := (div_lt_iff₀ hε).mp h1
      linarith
    obtain ⟨N₀, hN₀⟩ := hcauchy M hM1
    refine ⟨N₀, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    have hle : |Real.log (c m : ℝ) / ((m : ℝ) * Real.log (m : ℝ)) -
        Real.log (c n : ℝ) / ((n : ℝ) * Real.log (n : ℝ))| ≤ 1 / (M : ℝ) := by
      rw [le_div_iff₀ hM_pos]
      exact hN₀ m hm n hn
    exact lt_of_le_of_lt hle h1M
  exact cauchySeq_tendsto_of_complete hcs
