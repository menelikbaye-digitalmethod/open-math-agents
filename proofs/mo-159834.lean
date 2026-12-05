import OMAStatements.S_mo_159834

-- Problem: pointwise convergence of continuous steps without epi-convergence (MathOverflow 159834)
-- Proof: f_n(x) = max 0 (min 1 (1 + (n+1) x)) is continuous, [0,1]-valued, tends to I pointwise
-- and to 0, 1 at -∞, +∞. Along u_n = -1/(n+1) → 0 we have f_n(u_n) = 0, so
-- liminf f_n(u_n) = 0 < 1 = I(0) and the epi-liminf inequality fails at 0.

namespace OMA.P159834

/-- The counterexample sequence. -/
noncomputable def f (n : ℕ) (x : ℝ) : ℝ := max 0 (min 1 (1 + ((n : ℝ) + 1) * x))

theorem f_nonneg_one (n : ℕ) (x : ℝ) (hx : 0 ≤ x) : f n x = 1 := by
  unfold f
  have : 0 ≤ ((n : ℝ) + 1) * x := mul_nonneg (by positivity) hx
  rw [min_eq_left (by linarith), max_eq_right (by norm_num)]

theorem f_neg_zero (n : ℕ) (x : ℝ) (hx : ((n : ℝ) + 1) * x ≤ -1) : f n x = 0 := by
  unfold f
  rw [min_eq_right (by linarith), max_eq_left (by linarith)]

end OMA.P159834

open OMA.S_mo_159834 OMA.P159834 Filter in
theorem OMA.solution : type_of% @OMA.S_mo_159834.main := by
  intro H
  have hE := H f (fun n => by unfold f; fun_prop)
    (fun n x => by unfold f; exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩)
    (fun x => by
      by_cases hx : 0 ≤ x
      · have : I x = 1 := by simp [I, hx]
        rw [this]
        exact tendsto_const_nhds.congr (fun n => (f_nonneg_one n x hx).symm)
      · push Not at hx
        have : I x = 0 := by simp [I, not_le.2 hx]
        rw [this]
        obtain ⟨N, hN⟩ := exists_nat_gt (-1 / x)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop N] with n hn
        symm
        apply f_neg_zero
        have h1 : (N : ℝ) ≤ n := by exact_mod_cast hn
        have h2 : -1 / x < (n : ℝ) + 1 := by linarith
        rw [div_lt_iff_of_neg hx] at h2
        linarith)
    (fun n => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_le_atBot (-1 / ((n : ℝ) + 1))] with x hx
      symm
      apply f_neg_zero
      have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [le_div_iff₀ hp] at hx
      linarith)
    (fun n => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      exact (f_nonneg_one n x hx).symm)
  have h0 := (hE 0).1 (fun n => -1 / ((n : ℝ) + 1)) (by
    have t : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have t2 := t.neg
    rw [neg_zero] at t2
    exact t2.congr (fun n => by ring))
  have hz : ∀ n : ℕ, f n (-1 / ((n : ℝ) + 1)) = 0 := fun n => by
    apply f_neg_zero
    have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [mul_div_assoc', mul_neg_one, neg_div, div_self hp.ne']
  simp only [hz, I, le_refl, if_true] at h0
  rw [Filter.liminf_const] at h0
  norm_num at h0
  exact absurd h0 (not_le.2 zero_lt_one)
