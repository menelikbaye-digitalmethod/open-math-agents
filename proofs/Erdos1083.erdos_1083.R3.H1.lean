import OMAReductions.R_Erdos1083_erdos_1083_R3

open Filter Topology
open scoped EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos1083_erdos_1083_R3.H1 := by
  intro h d hd
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  let o : ℕ → ℝ := fun n =>
    2 / (d : ℝ) - Real.log (minimalDistinctDistances (ℝ^d) n : ℝ) / Real.log n
  refine ⟨o, ?_, ?_⟩
  · rw [show (1 : ℕ → ℝ) = fun _ => (1 : ℝ) from rfl, Asymptotics.isLittleO_one_iff,
      Metric.tendsto_atTop]
    intro ε hε
    set j : ℕ := ⌈1 / ε⌉₊ with hjdef
    have hjε : 1 < ((j : ℝ) + 1) * ε := by
      have h1 : 1 / ε ≤ (j : ℝ) := Nat.le_ceil _
      have h3 : 1 / ε * ε = 1 := by field_simp
      nlinarith
    obtain ⟨N, hN⟩ := h d hd j
    refine ⟨max N 2, fun n hn => ?_⟩
    obtain ⟨hD1, hup, hlow⟩ := hN n (le_trans (le_max_left _ _) hn)
    set D : ℕ := minimalDistinctDistances (ℝ^d) n with hD
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
    have ha : 0 < Real.log n := Real.log_pos (by linarith)
    have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD1
    have hb : 0 ≤ Real.log D := Real.log_nonneg hDr
    have hupr : (D : ℝ) ^ (d * (j + 1)) ≤ (n : ℝ) ^ (2 * (j + 1) + d) := by exact_mod_cast hup
    have hlowr : (n : ℝ) ^ (2 * (j + 1)) ≤ (D : ℝ) ^ (d * (j + 1)) * (n : ℝ) ^ d := by
      exact_mod_cast hlow
    have l1 := Real.log_le_log (by positivity) hupr
    have l2 := Real.log_le_log (by positivity) hlowr
    rw [Real.log_pow, Real.log_pow] at l1
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_pow] at l2
    push_cast at l1 l2
    rw [Real.dist_eq, sub_zero]
    show |2 / (d : ℝ) - Real.log (D : ℝ) / Real.log n| < ε
    have hden : 0 < (d : ℝ) * ((j : ℝ) + 1) * Real.log n := by positivity
    have e : 2 / (d : ℝ) - Real.log (D : ℝ) / Real.log n
        = (2 * ((j : ℝ) + 1) * Real.log n - (d : ℝ) * ((j : ℝ) + 1) * Real.log D)
          / ((d : ℝ) * ((j : ℝ) + 1) * Real.log n) := by
      field_simp
    rw [e, abs_div, abs_of_pos hden, div_lt_iff₀ hden]
    have habs : |2 * ((j : ℝ) + 1) * Real.log n - (d : ℝ) * ((j : ℝ) + 1) * Real.log D|
        ≤ (d : ℝ) * Real.log n := by
      rw [abs_le]; constructor <;> nlinarith
    have : (d : ℝ) * Real.log n < ε * ((d : ℝ) * ((j : ℝ) + 1) * Real.log n) := by
      have hda : 0 < (d : ℝ) * Real.log n := mul_pos hdpos ha
      nlinarith
    linarith
  · obtain ⟨N, hN⟩ := h d hd 0
    filter_upwards [eventually_ge_atTop (max N 2)] with n hn
    obtain ⟨hD1, -, -⟩ := hN n (le_trans (le_max_left _ _) hn)
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
    have ha : 0 < Real.log n := Real.log_pos (by linarith)
    have hDr : (0 : ℝ) < (minimalDistinctDistances (ℝ^d) n : ℝ) := by exact_mod_cast hD1
    show (minimalDistinctDistances (ℝ^d) n : ℝ) = (n : ℝ) ^ ((2 : ℝ) / (d : ℝ) -
      (2 / (d : ℝ) - Real.log (minimalDistinctDistances (ℝ^d) n : ℝ) / Real.log n))
    rw [sub_sub_cancel, Real.rpow_def_of_pos (by linarith), mul_div_cancel₀ _ ha.ne',
      Real.exp_log hDr]
