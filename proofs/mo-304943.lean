import OMAStatements.S_mo_304943
import Mathlib

/-! At order zero on the real line, the bounded cusp has a nonvanishing
one-half Hölder quotient at the origin. Every continuously differentiable
approximant is locally Lipschitz there. -/

open Set Filter
open scoped Topology
open OMA.S_mo_304943

private noncomputable def cusp (x : ℝ) : ℝ := min (Real.sqrt |x|) 1

private lemma cusp_bound (x y : ℝ) :
    |cusp x - cusp y| ≤ Real.sqrt |x - y| := by
  have step (s t : ℝ) (ht : 0 ≤ t) (h : s ≤ t + |x-y|) :
      Real.sqrt s ≤ Real.sqrt t + Real.sqrt |x-y| := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt ht, Real.sq_sqrt (abs_nonneg (x-y)),
      mul_nonneg (Real.sqrt_nonneg t) (Real.sqrt_nonneg |x-y|)]
  have tri := abs_abs_sub_abs_le_abs_sub x y
  have hab := abs_le.mp tri
  have hroot : abs (Real.sqrt |x| - Real.sqrt |y|) ≤ Real.sqrt |x-y| := by
    apply abs_le.mpr
    constructor
    · linarith [step |y| |x| (abs_nonneg _) (by linarith)]
    · linarith [step |x| |y| (abs_nonneg _) (by linarith)]
  exact (abs_min_sub_min_le_max _ _ _ _).trans (by simpa using hroot)

private lemma cusp_holder : BoundaryZeroHolder 0 (1/2) univ cusp := by
  rw [BoundaryZeroHolder, closure_univ, frontier_univ]
  refine ⟨?_, ⟨1, zero_le_one, ?_⟩, ⟨1, zero_le_one, ?_⟩, by simp⟩
  · change ContDiffOn ℝ 0 cusp univ
    rw [contDiffOn_zero]
    exact (show Continuous cusp by unfold cusp; fun_prop).continuousOn
  · intro j hj x _
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
    rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs, abs_of_nonneg (by exact le_min (Real.sqrt_nonneg _) zero_le_one : 0 ≤ cusp x)]
    exact min_le_right ..
  · intro x _ y _
    simpa only [iteratedFDerivWithin_zero_eq_comp, Function.comp_apply, ← map_sub,
      LinearIsometryEquiv.norm_map, Real.norm_eq_abs, one_mul, Real.dist_eq, ← Real.sqrt_eq_rpow] using cusp_bound x y

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304943.main) := by
  intro h
  have hdom : RegularDomain (0 + 1) (1/2) (univ : Set ℝ) := by
    exact ⟨isOpen_univ, isConnected_univ, by simp⟩
  obtain ⟨g, hg, hclose⟩ := h ℝ 0 (1/2) univ (by norm_num) (by norm_num) hdom cusp cusp_holder (1/2) (by norm_num)
  have smooth : ContDiff ℝ 1 g := by simpa [contDiffOn_univ] using hg.1
  obtain ⟨K, U, hU, hlip⟩ := (smooth.contDiffAt (x := 0)).exists_lipschitzOnWith
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨u, hu, hu'⟩ := exists_between (show (0:ℝ) < min δ (min 1 (1 / (2 * ((K:ℝ) + 1)))) by positivity)
  have hud : u < δ := hu'.trans_le (min_le_left ..)
  have hu1 : u < 1 := (hu'.trans_le (min_le_right ..)).trans_le (min_le_left ..)
  have huK : u * (2 * ((K:ℝ)+1)) < 1 := (lt_div_iff₀ (by positivity)).mp ((hu'.trans_le (min_le_right ..)).trans_le (min_le_right ..))
  have huU : u^2 ∈ U := hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg u)]; nlinarith [mul_pos hu (sub_pos.mpr hu1)])
  have hl := hlip.dist_le_mul _ huU 0 (mem_of_mem_nhds hU)
  simp only [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg u)] at hl
  have hc := hclose.2 (u^2) (by simp) 0 (by simp)
  simp only [iteratedFDerivWithin_zero_eq_comp, Function.comp_apply, ← map_sub,
    LinearIsometryEquiv.norm_map, Real.norm_eq_abs, Real.dist_eq, sub_zero, ← Real.sqrt_eq_rpow,
    abs_of_nonneg (sq_nonneg u), Real.sqrt_sq hu.le, cusp, abs_zero, Real.sqrt_zero,
    min_eq_left hu1.le, min_eq_left zero_le_one, zero_sub, sub_neg_eq_add] at hc
  have hlinear := (abs_le.mp hc).2
  have hdiff := (le_abs_self (g (u^2) - g 0)).trans hl
  nlinarith [mul_pos hu (show 0 < 1 / 2 - (K:ℝ) * u by linarith)]
