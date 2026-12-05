import OMAStatements.S_mo_261818
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_261818.main := by
  intro x hx
  set φ : ℝ := (1 + Real.sqrt 5) / 2 with hφ
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5p : 2 < Real.sqrt 5 := by
    rw [show (2:ℝ) = Real.sqrt 4 by rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hφ1 : 1 < φ := by rw [hφ]; linarith
  have hφpos : 0 < φ := by linarith
  have hφeq : 1 + 1 / φ = φ := by
    field_simp
    rw [hφ]; nlinarith
  set f : ℝ → ℝ := fun y => 1 + 1 / y with hf
  set a : ℕ → ℝ := fun n => f^[n] x with ha
  have hstep : ∀ n, a (n + 1) = 1 + 1 / a n := by
    intro n; simp only [ha]; rw [Function.iterate_succ_apply']
  have hpos : ∀ n, 0 < a n := by
    intro n
    induction n with
    | zero => simpa [ha] using hx
    | succ n ih => rw [hstep]; positivity
  have hge1 : ∀ n, 1 ≤ a (n + 1) := by
    intro n; rw [hstep]; have := hpos n; have : 0 < 1 / a n := by positivity
    linarith
  have hcontr : ∀ n, |a (n + 2) - φ| ≤ |a (n + 1) - φ| / φ := by
    intro n
    have hy := hge1 n
    have hyp : 0 < a (n + 1) := hpos (n + 1)
    rw [hstep (n + 1)]
    have : 1 + 1 / a (n + 1) - φ = (φ - a (n + 1)) / (a (n + 1) * φ) := by
      have e1 : 1 + 1 / a (n + 1) - φ = 1 / a (n + 1) - 1 / φ := by linarith
      rw [e1]
      field_simp
    rw [this, abs_div, abs_sub_comm, abs_of_pos (by positivity : 0 < a (n + 1) * φ)]
    rw [div_le_div_iff₀ (by positivity) hφpos]
    have h0 := abs_nonneg (a (n + 1) - φ)
    have := mul_nonneg h0 (mul_nonneg hφpos.le (sub_nonneg.mpr hy))
    nlinarith
  have hbound : ∀ n, |a (n + 1) - φ| ≤ |a 1 - φ| * (1 / φ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc |a (n + 1 + 1) - φ| ≤ |a (n + 1) - φ| / φ := hcontr n
        _ ≤ (|a 1 - φ| * (1 / φ) ^ n) / φ := by gcongr
        _ = |a 1 - φ| * (1 / φ) ^ (n + 1) := by rw [pow_succ]; ring
  have hlim : Tendsto (fun n => a (n + 1)) atTop (𝓝 φ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have ht : Tendsto (fun n : ℕ => |a 1 - φ| * (1 / φ) ^ n) atTop (𝓝 0) := by
      have := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0:ℝ) ≤ 1 / φ)
        ((div_lt_one hφpos).mpr hφ1)
      simpa using this.const_mul (|a 1 - φ|)
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) ht
    rw [Real.norm_eq_abs]; exact hbound n
  exact (tendsto_add_atTop_iff_nat 1).mp hlim
