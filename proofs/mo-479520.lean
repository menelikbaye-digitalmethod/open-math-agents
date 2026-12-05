import OMAStatements.S_mo_479520
import Mathlib
open OMA.S_mo_479520
noncomputable section
private def proj : C(K,Circle) := by
  let g : ℝ × Circle → Circle := fun a => Circle.exp a.1
  have hg : ∀ a b, seam a b → g a = g b := by
    intro a b h
    subst b
    simp [g, Circle.exp_add, Circle.exp_two_pi]
  exact ⟨Quot.lift g hg, continuous_quot_lift hg (Circle.exp.continuous.comp continuous_fst)⟩
private def twist (n : ℕ) : M ≃ₜ M where
  toFun a := (a.1, a.2 * (proj a.1)^n)
  invFun a := (a.1, a.2 / (proj a.1)^n)
  left_inv := by intro a; simp
  right_inv := by intro a; simp
private def line : C(ℝ,M) := ⟨fun x => (Quot.mk seam (x,1),1), by fun_prop⟩
private lemma eval_twist (n : ℕ) (x : ℝ) : ((twist n) (line x)).2 = Circle.exp (n*x) := by
  change 1 * Circle.exp x ^ n = _
  rw [one_mul]
  induction n with
  | zero => simp [Circle.exp_zero]
  | succ n ih => rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, Circle.exp_add]
private lemma line_period_point : line (2*Real.pi) = line 0 := by
  change (Quot.mk seam (2*Real.pi,1),1) = (Quot.mk seam (0,1),1)
  apply Prod.ext
  · symm
    apply Quot.sound
    simp [seam]
  · rfl
theorem OMA.solution : type_of% @OMA.S_mo_479520.main := by
  refine ⟨twist, ?_⟩
  intro i j hh
  obtain ⟨H⟩ := hh
  let T := 2 * Real.pi
  let F : C(unitInterval × ℝ,Circle) := ⟨fun tx => (H (tx.1, line tx.2)).2, by fun_prop⟩
  have h0 (x : ℝ) : F (0,x) = Circle.exp (i*x) := by
    change (H (0,line x)).2 = _
    rw [H.apply_zero]; exact eval_twist i x
  have h1 (x : ℝ) : F (1,x) = Circle.exp (j*x) := by
    change (H (1,line x)).2 = _
    rw [H.apply_one]; exact eval_twist j x
  let f : C(ℝ,ℝ) := ⟨fun x => i*x, by fun_prop⟩
  let cov := Circle.isCoveringMap_exp
  let L := cov.liftHomotopy F f h0
  have lift (t : unitInterval) (x : ℝ) : Circle.exp (L (t,x)) = F (t,x) := congrFun (cov.liftHomotopy_lifts F f h0) (t,x)
  have start (x : ℝ) : L (0,x) = i*x := cov.liftHomotopy_zero F f h0 x
  have per (t : unitInterval) : F (t,T) = F (t,0) := by
    change (H (t,line (2*Real.pi))).2 = (H (t,line 0)).2
    rw [line_period_point]
  have c₁ := cov.const_of_comp (g := fun t : unitInterval => L (t,T) - L (t,0)) (by fun_prop) (by
    intro a b
    simp [Circle.exp_sub, lift, per]) 1 0
  have c₂ := cov.const_of_comp (g := fun x : ℝ => L (1,x) - j*x) (by fun_prop) (by
    intro a b
    simp [Circle.exp_sub, lift, h1]) T 0
  rw [start, start] at c₁
  have ht : 0 < T := by dsimp [T]; positivity
  have eq : (i:ℝ)*T = j*T := by linarith
  exact_mod_cast (mul_right_cancel₀ ht.ne' eq)
