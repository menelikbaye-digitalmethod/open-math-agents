import OMAStatements.S_mo_273017
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_273017.main := by
  constructor
  · intro C
    let H := |C|+1
    have hp : 0 < H := by dsimp [H]; positivity
    let x := fun t : ℝ => Real.exp ((1+H)*t)
    refine ⟨fun u => H*u,x,H,hp, mul_zero _, ?_, ?_, ?_, ?_, ?_⟩
    · intro u v
      rw [← mul_sub, abs_mul, abs_of_pos hp]
    · dsimp [x]; fun_prop
    · simp [x]
    · intro t ht
      constructor
      · apply Real.one_le_exp; positivity
      · have hd (s : ℝ) : HasDerivAt x ((1+H)*x s) s := by
          simpa [x,mul_comm,mul_left_comm,mul_assoc] using (((hasDerivAt_id s).const_mul (1+H)).exp)
        have hc : Continuous x := by dsimp [x]; fun_prop
        have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := t) (fun s _ => hd s) ((continuous_const.mul hc).intervalIntegrable _ _)
        rw [intervalIntegral.integral_const_mul] at hf ⊢
        linarith
    · have hh := Real.add_one_le_exp (1+H)
      have hh' := le_abs_self (Real.exp (1+H)-1)
      simp only [x,mul_zero,Real.exp_zero,abs_one,mul_one]
      dsimp [H] at hh hh' ⊢
      linarith [le_abs_self C]
  · intro A B m U W hA hB hU hs hw
    have aux : ∀ n ≤ m, 1+U n ≤ (1+A+B)^n * (1+U 0) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        intro hn
        have hl : n < m := by omega
        have H := mul_le_mul_of_nonneg_left (ih (Nat.le_of_lt hl)) (by linarith : 0 ≤ 1+A+B)
        calc
          1+U (n+1) ≤ (1+A+B)*(1+U n) := by nlinarith [hs n hl, hw n hl, mul_nonneg hA (hU n)]
          _ ≤ _ := H.trans_eq (by rw [pow_succ]; ring)
    exact aux m le_rfl
