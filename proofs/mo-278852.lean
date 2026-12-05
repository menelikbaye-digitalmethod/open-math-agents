import OMAStatements.S_mo_278852
import Mathlib
open OMA.S_mo_278852 Polynomial
private theorem plus {R : Type*} [CommRing R] [CharP R 2] (c x y z w : R) : P c (x+z) (y+w) = P c x y + P c z w := by
 unfold P
 have two : (2:R)=0 := CharP.cast_eq_zero R 2
 simp only [add_sq, two, zero_mul, add_zero]
 ring
private theorem ns (a b : K) (hb : b ≠ 0) : a*a ≠ s*(b*b) := by
 intro h
 have ha : a ≠ 0 := by intro e; simp [e, RatFunc.X_ne_zero, hb] at h
 have := congrArg RatFunc.intDegree h
 rw [RatFunc.intDegree_mul ha ha, RatFunc.intDegree_mul RatFunc.X_ne_zero (mul_ne_zero hb hb), RatFunc.intDegree_mul hb hb, RatFunc.intDegree_X] at this
 omega
theorem OMA.solution : type_of% @OMA.S_mo_278852.main := by
 refine ⟨?_, ?_, ?_⟩
 · intro R _ _ c
   have two : (2:R)=0 := CharP.cast_eq_zero R 2
   refine ⟨?_, ?_, ?_, ?_, ?_⟩
   · intro a b d
     simp only [op, plus]; ext <;> ring
   · rintro ⟨x,y,t,z⟩
     refine ⟨by simp [op,P], by simp [op,P], ⟨(x,y,t,z+P c x y*t), ?_, ?_⟩⟩ <;> simp [op, CharTwo.add_self_eq_zero, add_comm, add_left_comm]
   · intro a
     constructor
     · intro h
       have h₁ := congrArg (fun v : V R => v.2.2.2) (h (0,0,1,0))
       have h₂ := congrArg (fun v : V R => v.2.2.2) (h (1,0,0,0))
       simpa [op,P] using And.intro h₁ h₂
     · rintro ⟨h,g⟩ b; simp [op,h,g,add_comm]
   · intro a b h; simp only [op,h,zero_mul,add_zero]; rfl
   · rintro r rfl x y
     have sq (a b : R) : (a+b)^2=a^2+b^2 := by rw [add_sq,two]; ring
     constructor
     · intro h; use x+r*y
       have e : (x+r*y)^2=y := by rw [sq,mul_pow]; unfold P at h; linear_combination h - y*two
       rw [e]; simp [add_assoc, CharTwo.add_self_eq_zero]
     · rintro ⟨u,rfl,rfl⟩; simp [P,sq,mul_pow,CharTwo.add_self_eq_zero,add_left_comm,add_comm]
 · intro x y h
   by_cases hy : y=0
   · simp [hy,P] at h ⊢; simp [h]
   by_contra! bad
   have two : (2:K[X])=0 := CharP.cast_eq_zero (K[X]) 2
   have eqn : x*x = C s*(y*y)+y := by
     unfold P at h; linear_combination h - (C s*(y*y)+y)*two
   have dy := natDegree_mul hy hy
   have dc := natDegree_C_mul (p:=y*y) (a:=s) RatFunc.X_ne_zero
   by_cases yd : y.natDegree=0
   · have bound := natDegree_add_le (C s*(y*y)) y
     rw [← eqn,dc,dy,yd] at bound
     by_cases hx : x=0
     · simp_all
     rw [natDegree_mul hx hx] at bound; omega
   have lt : y.natDegree < (C s*(y*y)).natDegree := by omega
   have lc := congrArg leadingCoeff eqn
   rw [add_comm (C s*(y*y)) y, leadingCoeff_add_of_degree_lt (degree_lt_degree lt)] at lc
   simp only [leadingCoeff_mul,leadingCoeff_C] at lc
   exact ns _ _ (leadingCoeff_ne_zero.mpr hy) lc
 · refine ⟨0,s⁻¹,?_,inv_ne_zero RatFunc.X_ne_zero⟩
   simp [P,pow_two,RatFunc.X_ne_zero,CharTwo.add_self_eq_zero]
