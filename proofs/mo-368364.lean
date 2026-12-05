import OMAStatements.S_mo_368364
import Mathlib
open OMA.S_mo_368364
theorem OMA.solution : type_of% @OMA.S_mo_368364.main := by
  intro n hn c hc ⟨s,b,h⟩
  let i : Fin n := ⟨0,hn⟩
  let p := fun y : Fin n → ℝ => y i
  have hp : ContDiff ℝ 2 p := contDiff_apply ℝ ℝ i
  have hd (j : Fin n) (x : Fin n → ℝ) : D p j x = if j = i then 1 else 0 := by
    by_cases hj : j = i
    · subst j; simp [D,p,deriv_id'']
    · simp [D,p,Function.update_of_ne (Ne.symm hj),hj]
  have hl (x : Fin n → ℝ) : lap p x = 0 := by simp [lap,hd]
  have he (x : Fin n → ℝ) (hx : (∑ j, (x j)^2) < 1) : - (c * x i) = s x * b i := by
    simpa [hl,hd,mul_ite] using h x hx p hp
  let q := fun y : Fin n → ℝ => (y i)^2
  have hq : ContDiff ℝ 2 q := hp.pow 2
  have dq (j : Fin n) (x : Fin n → ℝ) : D q j x = if j = i then 2*x i else 0 := by
    by_cases hj : j = i
    · subst j; simp [D,q,deriv_pow]
    · simp [D,q,Function.update_of_ne (Ne.symm hj),hj]
  have lq (x : Fin n → ℝ) : lap q x = 2 := by
    unfold lap
    have aux (j : Fin n) : deriv (fun t : ℝ => D q j (Function.update x j t)) (x j) = if j = i then 2 else 0 := by
      by_cases hj : j = i
      · subst j; simp [dq,deriv_const_mul_field,deriv_id'']
      · simp [dq,hj]
    simp [aux]
  have hz := h 0 (by simp) q hq
  simp [dq,lq] at hz
  have hb := he 0 (by simp)
  simp at hb
  have hbi : b i = 0 := by rcases hb with hs | hb' <;> linarith
  let x : Fin n → ℝ := fun j => if j = i then 1/2 else 0
  have hx : (∑ j, (x j)^2) < 1 := by norm_num [x,apply_ite (fun a : ℝ => a^2)]
  have := he x hx
  simp [x,hbi] at this
  linarith
