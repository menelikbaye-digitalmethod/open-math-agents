import OMAStatements.S_mo_422652
import Mathlib
open OMA.S_mo_422652
private theorem dd (a x : ℝ) : deriv (deriv (p a)) x = -2*a := by
  have h (y : ℝ) : HasDerivAt (p a) (a*(1-y)-a*y) y := by
    have H := ((hasDerivAt_id y).const_mul a).mul ((hasDerivAt_const y (1:ℝ)).sub (hasDerivAt_id y))
    change HasDerivAt (p a) (a*1*(1-y)+a*y*(0-1)) y at H
    convert H using 1 <;> ring
  rw [show deriv (p a) = fun y => a*(1-y)-a*y by funext y; exact (h y).deriv]
  have H := (((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).const_mul a).sub ((hasDerivAt_id x).const_mul a)
  change HasDerivAt (fun y : ℝ => a*(1-y)-a*y) (a*(0-1)-a*1) x at H
  rw [H.deriv]; ring

theorem OMA.solution : type_of% @OMA.S_mo_422652.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro a
    rw [dd]; simp [p]
  · intro x; rw [dd]; norm_num
  · intro n hn
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have err (i : ℕ) (t : ℝ) : p 1 (((i:ℝ)+t)/n) - elem n i t = t*(1-t)/(n:ℝ)^2 := by
      unfold elem v p; push_cast; field_simp; ring
    refine ⟨by simp [v,p], by simp [v,p,hn'], ?_, ?_, ?_⟩
    · intro i hi; unfold v p; push_cast; field_simp; ring
    · intro i hi t ht; rw [err, abs_of_nonneg (div_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg _))]; field_simp; nlinarith [sq_nonneg (2*t-1)]
    · have h := err 0 (1/2); simp only [Nat.cast_zero,zero_add] at h; rw [h, abs_of_nonneg (by positivity)]; field_simp; ring
