/-
AI-assisted (Claude). Credit @timlantin.

mo-327308: strictly increasing bounded sequences x, y with |x_n - sup x| / |y_n - sup y| -> 1
such that no function analytic at sup x satisfies f(x_n) = y_n along a subsequence.

Construction: x_n = -1/(n+1), y_n = x_n - exp(-(n+1)^2); both suprema are 0.
The idea is Christian Remling's (https://mathoverflow.net/a/327332): a function g analytic at 0
that is not identically zero near 0 is z^m * h(z) with h(0) nonzero, hence |g(z)| >= c |z|^m
near 0. Applied to g = f - id, whose values at x_n are -exp(-(n+1)^2), this contradicts
N^m exp(-N^2) -> 0.
-/
import OMAStatements.S_mo_327308

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_327308.main := by
  -- N^m exp(-N^2) -> 0 along N = n + 1
  have hP : ∀ m : ℕ, Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ m * Real.exp (-((n : ℝ) + 1) ^ 2))
      atTop (𝓝 0) := by
    intro m
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp h1
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) h2
    have hN : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have : Real.exp (-((n : ℝ) + 1) ^ 2) ≤ Real.exp (-((n : ℝ) + 1)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact mul_le_mul_of_nonneg_left this (by positivity)
  obtain ⟨x, hx⟩ : ∃ x : ℕ → ℝ, ∀ n, x n = -(1 / ((n : ℝ) + 1)) := ⟨_, fun _ => rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℕ → ℝ, ∀ n, y n = x n - Real.exp (-((n : ℝ) + 1) ^ 2) :=
    ⟨_, fun _ => rfl⟩
  have hpos : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by positivity
  have hxm : StrictMono x := by
    refine strictMono_nat_of_lt_succ (fun n => ?_)
    rw [hx, hx, neg_lt_neg_iff]
    push_cast
    exact one_div_lt_one_div_of_lt (hpos n) (by linarith)
  have hym : StrictMono y := by
    refine strictMono_nat_of_lt_succ (fun n => ?_)
    rw [hy, hy]
    have h1 := hxm (Nat.lt_succ_self n)
    have h2 : Real.exp (-(((n + 1 : ℕ) : ℝ) + 1) ^ 2) < Real.exp (-((n : ℝ) + 1) ^ 2) := by
      apply Real.exp_lt_exp.mpr
      push_cast
      nlinarith [hpos n]
    linarith
  have hx0 : Tendsto x atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
    rw [neg_zero] at h
    exact h.congr (fun n => (hx n).symm)
  have he0 : Tendsto (fun n : ℕ => Real.exp (-((n : ℝ) + 1) ^ 2)) atTop (𝓝 0) := by
    have h := hP 0
    simpa using h
  have hy0 : Tendsto y atTop (𝓝 0) := by
    have h := hx0.sub he0
    rw [sub_zero] at h
    exact h.congr (fun n => (hy n).symm)
  have bx : Bornology.IsBounded (Set.range x) := Metric.isBounded_range_of_tendsto x hx0
  have by' : Bornology.IsBounded (Set.range y) := Metric.isBounded_range_of_tendsto y hy0
  have supx : ⨆ k, x k = 0 :=
    tendsto_nhds_unique (tendsto_atTop_ciSup hxm.monotone bx.bddAbove) hx0
  have supy : ⨆ k, y k = 0 :=
    tendsto_nhds_unique (tendsto_atTop_ciSup hym.monotone by'.bddAbove) hy0
  have absx : ∀ n, |x n| = 1 / ((n : ℝ) + 1) := by
    intro n
    rw [hx, abs_neg, abs_of_pos (one_div_pos.mpr (hpos n))]
  have absy : ∀ n, |y n| = 1 / ((n : ℝ) + 1) + Real.exp (-((n : ℝ) + 1) ^ 2) := by
    intro n
    have : y n = -(1 / ((n : ℝ) + 1) + Real.exp (-((n : ℝ) + 1) ^ 2)) := by
      rw [hy, hx]; ring
    rw [this, abs_neg, abs_of_pos (add_pos (one_div_pos.mpr (hpos n)) (Real.exp_pos _))]
  refine ⟨x, y, hxm, hym, bx, by', ⟨1, one_pos, ?_⟩, ?_⟩
  · rw [supx, supy]
    have h1 : Tendsto (fun n : ℕ => 1 / (1 + ((n : ℝ) + 1) ^ 1 * Real.exp (-((n : ℝ) + 1) ^ 2)))
        atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).div
        ((tendsto_const_nhds (x := (1 : ℝ))).add (hP 1)) (by norm_num)
      rw [add_zero, div_one] at h
      exact h
    refine h1.congr (fun n => ?_)
    rw [sub_zero, sub_zero, absx, absy]
    have := hpos n
    have he := Real.exp_pos (-((n : ℝ) + 1) ^ 2)
    field_simp
  · rw [supx]
    rintro ⟨f, hf, φ, hφ, hfe⟩
    have hg : AnalyticAt ℝ (fun z => f z - z) 0 := hf.sub analyticAt_id
    have ht : Tendsto (fun k => x (φ k)) atTop (𝓝 0) := hx0.comp hφ.tendsto_atTop
    have hgv : ∀ k, f (x (φ k)) - x (φ k) = -Real.exp (-((φ k : ℝ) + 1) ^ 2) := by
      intro k
      rw [hfe, hy]; ring
    have hnz : ¬ ∀ᶠ z in 𝓝 (0 : ℝ), (fun z => f z - z) z = 0 := by
      intro h
      obtain ⟨k, hk⟩ := (ht.eventually h).exists
      have hk' : f (x (φ k)) - x (φ k) = 0 := hk
      rw [hgv] at hk'
      exact (Real.exp_pos _).ne' (neg_eq_zero.mp hk')
    obtain ⟨m, h', hh', hh0, hev⟩ := hg.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hnz
    have hc : ∀ᶠ z in 𝓝 (0 : ℝ), |h' 0| / 2 < |h' z| :=
      hh'.continuousAt.abs.eventually (lt_mem_nhds (half_lt_self (abs_pos.mpr hh0)))
    have hsmall : ∀ᶠ k in atTop,
        ((φ k : ℝ) + 1) ^ m * Real.exp (-((φ k : ℝ) + 1) ^ 2) < |h' 0| / 2 :=
      (((hP m).comp hφ.tendsto_atTop).eventually
        (gt_mem_nhds (half_pos (abs_pos.mpr hh0))))
    obtain ⟨k, hk1, hk2, hk3⟩ := ((ht.eventually hev).and ((ht.eventually hc).and hsmall)).exists
    have hk1' : f (x (φ k)) - x (φ k) = (x (φ k) - 0) ^ m * h' (x (φ k)) := hk1
    rw [hgv, sub_zero] at hk1'
    have habs := congrArg abs hk1'
    rw [abs_neg, abs_of_pos (Real.exp_pos _), abs_mul, abs_pow, absx] at habs
    rw [habs] at hk3
    have hN := hpos (φ k)
    have hone : ((φ k : ℝ) + 1) ^ m * (1 / ((φ k : ℝ) + 1)) ^ m = 1 := by
      rw [← mul_pow, mul_one_div_cancel hN.ne', one_pow]
    rw [← mul_assoc, hone, one_mul] at hk3
    exact lt_asymm hk2 hk3
