import OMAStatements.S_mo_348620
import Mathlib
open Set Filter
open scoped Topology
theorem OMA.solution : type_of% @OMA.S_mo_348620.main := by
 intro a z e y he hy hd hc hr hs
 let S := fun x : ℝ => x+y x
 let D := fun x : ℝ => (a*y x-x^2)/((y x)^2-a*x)
 let Q := fun s : ℝ => (s+a)*(4-s^3+3*a*s^2)/3
 let g := fun s : ℝ => -e / Real.sqrt (Q s)
 have der : ∀ x ∈ uIcc 0 z, HasDerivAt y (D x) x := by
  intro x hx
  have H := (hd x hx).hasDerivAt
  have P := (((hasDerivAt_id x).pow 3).add (H.pow 3)).sub ((((hasDerivAt_id x).const_mul (3*a)).mul H))
  have P' := P.congr_of_eventuallyEq (f₁ := fun _ => (1:ℝ)) (by filter_upwards [hc x hx] with t ht using ht.symm)
  have E := P'.unique (hasDerivAt_const x (1:ℝ))
  dsimp at E
  have ed : D x = deriv y x := by
   apply (div_eq_iff (hr x hx)).2
   nlinarith only [E]
  exact ed ▸ H
 have sc : ContinuousOn y (uIcc 0 z) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
 have dc : ContinuousOn D (uIcc 0 z) := by
  unfold D
  apply ContinuousOn.div _ _ hr <;> fun_prop
 have root : ∀ x ∈ uIcc 0 z, Real.sqrt (Q (S x)) = e*(x+y x+a)*(x-y x) := by
  intro x hx
  have c := mem_of_mem_nhds (s := {t : ℝ | t^3+(y t)^3-3*a*t*y t=1}) (hc x hx)
  change x^3 + (y x)^3 - 3*a*x*y x = 1 at c
  have eq : Q (S x) = (e*(x+y x+a)*(x-y x))^2 := by
   dsimp [Q,S]
   linear_combination -(4/3 : ℝ)*(x+y x+a)*c - ((x+y x+a)*(x-y x))^2*he
  rw [eq, Real.sqrt_sq_eq_abs, abs_of_pos (hs x hx)]
 have gc : ContinuousOn g (S '' uIcc 0 z) := by
  apply ContinuousOn.div continuousOn_const
  · unfold Q
    fun_prop
  · rintro _ ⟨x,hx,rfl⟩
    exact (root x hx) ▸ (hs x hx).ne'
 have sub := intervalIntegral.integral_comp_mul_deriv' (f := S) (f' := fun x => 1+D x) (g := g) (fun x hx => (hasDerivAt_id x).add (der x hx)) (continuousOn_const.add dc) gc
 have start : S 0 = 1 := by simp [S,hy]
 rw [start] at sub
 refine Eq.trans (intervalIntegral.integral_congr ?_) sub
 intro x hx
 change 1 / ((y x)^2-a*x) = (-e / Real.sqrt (Q (S x))) * (1+D x)
 rw [root x hx, div_mul_eq_mul_div, eq_div_iff (hs x hx).ne']
 dsimp [D]
 field_simp [hr x hx] <;> ring
