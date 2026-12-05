import OMAStatements.S_mo_474741

/-!
Proof (a counterexample). Take `n = 1` and `f(x, y, z) = x₀²` (constant in `y` and `z`). It is
analytic, `f 0 = 0`, and all its first derivatives at `0` vanish, so `X = 0` solves the matrix
equation. But `f(x, φ x, φ (φ x)) = x₀² ≠ 0` for every `x ≠ 0`, so no `φ` works on a
neighbourhood of `0`.
-/

open OMA.S_mo_474741 Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_474741.main := by
  intro h
  let f : V 1 × V 1 × V 1 → V 1 := fun p _ => p.1 0 ^ 2
  have hfa : AnalyticAt ℝ f 0 := by
    rw [analyticAt_pi_iff]
    intro _
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp
      (ContinuousLinearMap.fst ℝ (V 1) (V 1 × V 1))).analyticAt 0 |>.pow 2
  have hd1 : fderiv ℝ (fun x : V 1 => f (x, 0, 0)) 0 = 0 := by
    have : HasFDerivAt (fun x : V 1 => f (x, 0, 0)) (0 : V 1 →L[ℝ] V 1) 0 := by
      have h1 := (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).hasFDerivAt
        (x := (0 : V 1))).pow 2).smul_const (fun _ : Fin 1 => (1 : ℝ))
      have hfun : (fun x : V 1 => f (x, 0, 0)) =
          fun x => (fun y : V 1 => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0 y) ^ 2) x •
            (fun _ : Fin 1 => (1 : ℝ)) := by
        funext x i; simp [f]
      rw [hfun]
      refine h1.congr_fderiv ?_
      ext; simp
    exact this.fderiv
  have hd2 : fderiv ℝ (fun y : V 1 => f (0, y, 0)) 0 = 0 := by
    have : (fun y : V 1 => f (0, y, 0)) = fun _ => 0 := by
      funext y i; simp [f]
    rw [this]; exact fderiv_const_apply _
  have hd3 : fderiv ℝ (fun z : V 1 => f (0, 0, z)) 0 = 0 := by
    have : (fun z : V 1 => f (0, 0, z)) = fun _ => 0 := by
      funext z i; simp [f]
    rw [this]; exact fderiv_const_apply _
  obtain ⟨φ, -, -, hev⟩ := h 1 f hfa (by funext i; simp [f]) ⟨0, by simp [hd1, hd2, hd3]⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  let x : V 1 := fun _ => ε / 2
  have hx : dist x 0 < ε := by
    rw [dist_zero_right, pi_norm_lt_iff hε]
    intro _
    simp only [x, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
    linarith
  have := congrFun (hball hx) 0
  simp only [f, x, Pi.zero_apply] at this
  have : ε / 2 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  linarith
