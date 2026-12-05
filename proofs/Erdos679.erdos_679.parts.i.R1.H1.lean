import OMAReductions.R_Erdos679_erdos_679_parts_i_R1

-- Credit: @Oceanswave
/-! `primeFactors` unfolding, denominator-clearing, and `Filter.Frequently` bridge
(`Erdos679.erdos_679.parts.i.R1.H1`). -/

open Filter Real
open scoped Classical

private lemma log_log_pos_of_gt_three {k : ℕ} (hk : 3 < k) :
    0 < Real.log (Real.log (k : ℝ)) := by
  have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 4 ≤ k)
  have he_lt : Real.exp 1 < (k : ℝ) := by
    linarith [Real.exp_one_lt_d9]
  have h1_lt : 1 < Real.log (k : ℝ) := by
    have := Real.log_lt_log (Real.exp_pos 1) he_lt
    rwa [Real.log_exp] at this
  exact Real.log_pos h1_lt

theorem OMA.solution : OMA.R_Erdos679_erdos_679_parts_i_R1.H1 := by
  intro h2 ε hε
  set m : ℕ := max 1 ⌈1 / ε⌉₊
  have hm1 : 1 ≤ m := le_max_left _ _
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hinv_le : 1 / (m : ℝ) ≤ ε := by
    have h1 : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h2' : (⌈1 / ε⌉₊ : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right 1 _
    have h3 : 1 / ε ≤ (m : ℝ) := h1.trans h2'
    rw [div_le_iff₀ hε] at h3
    rw [div_le_iff₀ hm_pos]
    linarith
  obtain ⟨K, hK3, hfreq⟩ := h2 m hm1
  refine ⟨K, ?_⟩
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨n, hnN, hbound⟩ := hfreq N
  refine ⟨n, hnN, fun k hkK hkn => ?_⟩
  have hll_pos : 0 < Real.log (Real.log (k : ℝ)) := log_log_pos_of_gt_three (by omega)
  have hlogk_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
  have hstep := hbound k hkK hkn
  rw [ArithmeticFunction.cardDistinctFactors_apply]
  rw [lt_div_iff₀ hll_pos]
  have hmul_le : (1 + 1 / (m : ℝ)) * Real.log (k : ℝ) ≤ (1 + ε) * Real.log (k : ℝ) := by
    nlinarith
  exact lt_of_lt_of_le hstep hmul_le
