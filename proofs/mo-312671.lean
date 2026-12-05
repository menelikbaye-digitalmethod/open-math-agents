import OMAStatements.S_mo_312671
import Mathlib
open OMA.S_mo_312671 MvPolynomial
private lemma prodC (b k x y z t : ℂ) : chart b k x y z * w b k t = chart b k x (y+t) (z+x*t) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [chart,w,ut,Matrix.mul_apply,Fin.sum_univ_four] <;> ring
private lemma base (b k x : ℂ) : v x = chart b k x 0 0 := by simp [v,chart]
theorem OMA.solution : type_of% @OMA.S_mo_312671.main := by
  intro a b c d e f hb
  dsimp only
  let k := b*c-e+d
  have hi : Function.Injective (fun p : ℂ × ℂ × ℂ => chart b k p.1 p.2.1 p.2.2) := by
    rintro ⟨x,y,z⟩ ⟨u,t,r⟩ h
    have h1 := congrArg (fun m : U => m 0 1) h
    have h2 := congrArg (fun m : U => m 1 3) h
    have h3 := congrArg (fun m : U => m 0 3) h
    change x+y=u+t at h1
    change b*y=b*t at h2
    change k*y+b*z=k*t+b*r at h3
    obtain rfl := mul_left_cancel₀ hb h2
    obtain rfl := add_right_cancel h1
    obtain rfl := mul_left_cancel₀ hb (add_left_cancel h3)
    rfl
  refine ⟨?_,?_,hi,?_,?_,?_⟩
  · intro t; ext i j; fin_cases i <;> fin_cases j <;> simp [ut,v,w,Matrix.mul_apply,Fin.sum_univ_four] <;> ring
  · intro t; ext i j; fin_cases i <;> fin_cases j <;> simp [ut,w,Matrix.mul_apply,Fin.sum_univ_four] <;> norm_num <;> ring
  · ext m; constructor
    · rintro ⟨s,t,rfl⟩
      exact ⟨s,-t,s*(-t),by simp [eqn],by rw [base b k,prodC]; simp [k]⟩
    · rintro ⟨x,y,z,h,rfl⟩
      simp [eqn,sub_eq_zero] at h
      subst z
      exact ⟨x,-y,by rw [base b k,prodC]; simp [k]⟩
  · intro x y; ext m; constructor
    · rintro ⟨⟨s,rfl⟩,_,⟨t,rfl⟩,h⟩
      change chart b k x y (x*y) * w b k t = v s at h
      rw [prodC,base b k s] at h
      have he := @hi (x,y+t,x*y+x*t) (s,0,0) h
      have hx := congrArg Prod.fst he
      change x=s at hx
      simp [hx]
    · rintro rfl
      refine ⟨⟨x,rfl⟩,_,⟨-y,rfl⟩,?_⟩
      change chart b k x y (x*y) * w b k (-y) = v x
      rw [prodC,base b k]; simp
  · intro h
    have hn : (Finsupp.single 0 1 + Finsupp.single 1 1 : Fin 3 →₀ ℕ) ≠ Finsupp.single 2 1 := by
      intro he
      have he' := congrArg (fun f : Fin 3 →₀ ℕ => f 0) he
      norm_num [Finsupp.single_apply] at he'
      revert he'; decide
    have hs : (Finsupp.single 0 1 + Finsupp.single 1 1 : Fin 3 →₀ ℕ) ∈ eqn.support := by simp [eqn,coeff_X,Ne.symm hn]
    have hd := le_totalDegree hs
    norm_num [Finsupp.sum_add_index] at hd h
    omega
