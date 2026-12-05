import OMAStatements.S_mo_190854
import Mathlib
open OMA.S_mo_190854

private theorem deriv_sq_real (x : ℝ) : HasDerivAt (fun z : ℝ => z^2) (2*x) x := by
  simpa using hasDerivAt_pow 2 x

private theorem poly_x (a y : ℝ) :
    (fun x => deriv (fun z : ℝ => a*z^2+2-y^2) x) = (fun x => a*(2*x)) := by
  funext x
  exact ((((deriv_sq_real x).const_mul a).add_const 2).sub_const (y^2)).deriv

private theorem poly_y (a x : ℝ) :
    deriv (fun y : ℝ => a*x^2+2-y^2) = (fun y => -(2*y)) := by
  funext y
  exact ((deriv_sq_real y).const_sub (a*x^2+2)).deriv

theorem OMA.solution : type_of% @OMA.S_mo_190854.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n M p v h
    have h1 := abs_real_inner_le_norm p v
    have h2 : (inner ℝ p v)^2 ≤ (‖p‖*‖v‖)^2 := by
      nlinarith [sq_abs (inner ℝ p v), mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ ‖p‖*‖v‖ + |inner ℝ p v| by positivity)]
    constructor
    · exact le_add_of_nonneg_right (by positivity)
    · unfold Q
      calc
        _ ≤ ‖v‖^2 + ‖p‖^2 * (‖p‖*‖v‖)^2 := by gcongr
        _ = (1+‖p‖^4)*‖v‖^2 := by ring
        _ ≤ _ := by gcongr
  · intro L
    let e : E 1 := EuclideanSpace.single 0 1
    have he : ‖e‖ = 1 := by simp [e]
    let k := |L|+2
    refine ⟨k • e, e, ?_⟩
    simp [Q, norm_smul, real_inner_smul_left, he, Real.norm_eq_abs]
    have hk : 1 < k := by dsimp [k]; linarith [abs_nonneg L]
    have hL : L < k := by dsimp [k]; linarith [le_abs_self L]
    have hk2 : k < k^2 := by nlinarith [mul_pos (show 0 < k-1 by linarith) (show 0 < k by linarith)]
    have hk4 : k^2 ≤ k^4 := by nlinarith [mul_nonneg (show 0 ≤ k^2-1 by linarith) (sq_nonneg k)]
    nlinarith
  · intro C
    let a := 32*|C|+1
    refine ⟨a, fun x y => a*x^2+2-y^2, by dsimp [a]; linarith [abs_nonneg C], by fun_prop, ?_, ?_⟩
    · intro x y hx hy
      constructor
      · have hl := (abs_lt.mp hy).1
        have hr := (abs_lt.mp hy).2
        nlinarith [mul_pos (by linarith : 0 < 1+y) (by linarith : 0 < 1-y), mul_nonneg (show 0 ≤ a by dsimp [a]; positivity) (sq_nonneg x)]
      · unfold xx yy
        rw [poly_x, poly_y]
        have hdx : deriv (fun z : ℝ => a * (2*z)) x = a*2 := by
          simpa only [id_eq, mul_one] using (((hasDerivAt_id x).const_mul (2:ℝ)).const_mul a).deriv
        have hdy : deriv (fun z : ℝ => -(2*z)) y = -2 := by
          change deriv (-(fun z : ℝ => 2 * id z)) y = -2
          simpa only [mul_one] using (((hasDerivAt_id y).const_mul (2:ℝ)).neg).deriv
        rw [hdx, hdy]
        ring
    · dsimp [a]
      nlinarith [le_abs_self C]
