import OMAStatements.S_mo_402025
import Mathlib
open OMA.S_mo_402025
private theorem expandShift {A : Type*} [Ring A] (x y c : A) (hx : x*c=c*x) (hy : y*c=c*y) :
 (x+c)*(y+c)*(x+c)-(y+c)*(x+c)*(y+c) = x*y*x-y*x*y+c*(x^2-y^2)+c*c*(x-y) := by
 have ax (z : A) : x*(c*z)=c*(x*z) := by rw [← mul_assoc,hx,mul_assoc]
 have ay (z : A) : y*(c*z)=c*(y*z) := by rw [← mul_assoc,hy,mul_assoc]
 noncomm_ring [hx,hy,ax,ay]
theorem OMA.solution : type_of% @OMA.S_mo_402025.main := by
 intro R A _ _ _ _ n hn G q hq T hQ hN k c hk hc
 dsimp only
 let f := algebraMap R A
 have sq (i) : T i ^ 2 = (f q - 1)*T i + f q := by
   have h := hQ i
   rw [map_sub,map_one] at h
   change T i ^ 2 + (1-f q)*T i - f q = 0 at h
   linear_combination (norm := noncomm_ring) h
 have cent (a : R) (x : A) : x*f a = f a*x := (Algebra.commutes a x).symm
 constructor
 · intro i
   change (T i+1)*(T i-f q)=0
   simp only [mul_sub,add_mul,one_mul,cent,← sq (i := i)] <;> linear_combination (norm := noncomm_ring) sq i
 · constructor
   · intro i j hij
     exact ((hN i j hij).add_right (cent c _)).add_left (Algebra.commutes c _)
   · intro i j _
     change skew (f k) (T i) (T j) ↔ (T i+f c)*(T j+f c)*(T i+f c) = _
     rw [← sub_eq_zero, expandShift _ _ _ (cent c _) (cent c _), sq, sq]
     have hh := congrArg f hc
     simp only [map_add,map_pow,map_mul,map_sub,map_one,map_neg] at hh
     unfold skew
     have he : f c*( (f q-1)*T i+f q-((f q-1)*T j+f q))+f c*f c*(T i-T j) = f k*(T j-T i) := by
       linear_combination (norm := noncomm_ring) hh * (T i-T j)
     rw [add_assoc, he]
