import OMAStatements.S_mo_32426
import Mathlib
open OMA.S_mo_32426
theorem OMA.solution : type_of% @OMA.S_mo_32426.main := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hrec (r : ℝ) (hr : r^2 = r+1) : Recurs (fun n => r^n) := by
    intro n
    dsimp
    rw [pow_add, hr, pow_succ]
    ring
  have hp := hrec p (by unfold p; nlinarith)
  have hq := hrec q (by unfold q; nlinarith)
  have hne : p-q ≠ 0 := by unfold p q; nlinarith
  refine ⟨hp,hq,?_⟩
  intro x hx
  let a := (x 1 - x 0*q)/(p-q)
  have ha : a*(p-q) = x 1 - x 0*q := div_mul_cancel₀ _ hne
  refine ⟨(a,x 0-a), ?_, ?_⟩
  · intro n
    induction n using Nat.twoStepInduction with
    | zero => simp
    | one => simp only [pow_one]; linarith only [ha]
    | more n h₀ h₁ =>
      have P : p^(n+2) = p^(n+1) + p^n := hp n
      have Q : q^(n+2) = q^(n+1) + q^n := hq n
      rw [hx n, h₀, h₁, P, Q]; ring
  · rintro ⟨b,d⟩ hb
    have h₀ := hb 0
    have h₁ := hb 1
    simp only [pow_zero, pow_one, mul_one] at h₀ h₁
    have h : (b-a)*(p-q) = 0 := by linear_combination -ha - h₁ + q*h₀
    have he := (mul_eq_zero.mp h).resolve_right hne
    apply Prod.ext <;> dsimp <;> linarith
