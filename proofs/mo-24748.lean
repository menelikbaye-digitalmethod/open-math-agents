import OMAStatements.S_mo_24748
import Mathlib
open OMA.S_mo_24748 MvPolynomial

private theorem ker {x y u v a b c d : ℝ}
    (S : x^2+y^2+u^2+v^2=1)
    (A : u*a+v*b+x*c+y*d=0) (B : -v*a+u*b+y*c-x*d=0)
    (C : x*a+y*b-u*c-v*d=0) (R : a+2*u*c-2*v*d=0)
    (H : -(a*y+x*b)/2 - 2*((c*v+u*d)*(u^2-v^2)+u*v*(2*u*c-2*v*d)) + 8/3*(a*u*v+x*c*v+x*u*d-b*(u^2-v^2)-y*(2*u*c-2*v*d))=0) : a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by
  let k := -y*a+x*b-v*c+u*d
  have ha : a = -y*k := by dsimp [k]; linear_combination u*A - v*B + x*C - a*S
  have hb : b = x*k := by dsimp [k]; linear_combination v*A + u*B + y*C - b*S
  have hc : c = -v*k := by dsimp [k]; linear_combination x*A + y*B - u*C - c*S
  have hd : d = u*k := by dsimp [k]; linear_combination y*A - x*B - v*C - d*S
  rw [ha,hb,hc,hd] at H
  rw [ha,hc,hd] at R
  have hr : (-y-4*u*v)*k=0 := by linear_combination R
  have hh : ((-y-4*u*v)^2 - (x^2+y^2)/2 - 2*(u^2+v^2)^2)*k=0 := by linear_combination H
  have hk : k=0 := by
    by_contra hn
    have hz := (mul_eq_zero.mp hr).resolve_right hn
    have hq := (mul_eq_zero.mp hh).resolve_right hn
    rw [hz] at hq
    have hp : u^2+v^2=0 := by
      by_contra hn'
      nlinarith only [hq, sq_nonneg x, sq_nonneg y, sq_pos_of_ne_zero hn']
    rw [hp] at hq
    linarith only [S,hp,show x^2+y^2=0 by nlinarith only [hq]]
  simp only [hk,mul_zero] at ha hb hc hd
  exact ⟨ha,hb,hc,hd⟩

theorem OMA.solution : type_of% @OMA.S_mo_24748.main := by
  classical
  let x : P := X 0
  let y : P := X 1
  let u : P := X 2
  let v : P := X 3
  refine ⟨C 4+x+u*u-v*v, C (-(1/2:ℝ))*x*y - C 2*u*v*(u*u-v*v) + C (8/3:ℝ)*(x*u*v-y*(u*u-v*v)), ?_⟩
  intro z S
  simp only [Fin.sum_univ_four] at S
  constructor
  · simp [x,u,v]
    nlinarith [sq_nonneg (z 0+1),sq_nonneg (z 1),sq_nonneg (z 2)]
  intro w _ A B E R H
  simp [D,H₁,H₂,H₃,x,y,u,v,Fin.sum_univ_four] at A B E R H
  obtain ⟨ha,hb,hc,hd⟩ := ker (x := z 0) (y := z 1) (u := z 2) (v := z 3) (a := w 0) (b := w 1) (c := w 2) (d := w 3) (by linear_combination S) (by linear_combination A/2) (by linear_combination B/2) (by linear_combination E/2) (by linear_combination R) (by linear_combination H)
  funext i
  fin_cases i <;> assumption
