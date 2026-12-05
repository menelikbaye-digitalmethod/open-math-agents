import OMAStatements.S_mo_308002
import Mathlib

open OMA.S_mo_308002

private theorem dup {R : Type*} [Ring R] (C : Calculus R) {x y z : R}
    (hx : x ∈ C.oneForms) (hy : y ∈ C.oneForms) (hz : z ∈ C.oneForms) :
    (x*y)*(x*z) = 0 ∧ (y*x)*(x*z) = 0 ∧ (y*x)*(z*x) = 0 ∧ (x*y)*(z*x) = 0 := by
  have h : (y*x)*(x*z) = 0 := by
    rw [mul_assoc, ← mul_assoc x, C.alt x hx, zero_mul, mul_zero]
  refine ⟨?_, h, ?_, ?_⟩
  · rw [C.anti x hx y hy, neg_mul, h, neg_zero]
  · rw [C.anti z hz x hx, mul_neg, h, neg_zero]
  · rw [C.anti x hx y hy, C.anti z hz x hx, neg_mul_neg, h]

private theorem triple {R : Type*} [Ring R] (C : Calculus R) {x y z : R}
    (hx : x ∈ C.oneForms) (hy : y ∈ C.oneForms) (hz : z ∈ C.oneForms) :
    C.D (x*(y*z)) = C.D x*(y*z) - C.D y*(x*z) + C.D z*(x*y) := by
  rw [C.leib x hx, C.leib y hy, mul_sub, ← mul_assoc x (C.D y), C.even y hy x,
    mul_assoc (C.D y), ← mul_assoc x y, C.even z hz (x*y)]
  abel

theorem OMA.solution : type_of% @OMA.S_mo_308002.main := by
  intro R _ C A hA
  rcases A with ⟨a,b,c,d,e,f⟩
  rcases hA with ⟨ha,hb,hc,hd,he,hf⟩
  dsimp at ha hb hc hd he hf
  dsimp [cs, pf, curvature]
  simp only [map_sub, map_add, triple C ha hb hc, triple C ha hd he,
    triple C hb hd hf, triple C hc he hf, C.leib a ha, C.leib b hb, C.leib c hc,
    C.dd, mul_zero, sub_zero, add_mul, sub_mul, mul_add, mul_sub, neg_mul, mul_neg]
  simp only [(dup C hb hd hc).1, (dup C hd hb he).2.1, (dup C hc he hb).2.2.2,
    (dup C he hc hd).2.2.1, (dup C ha hd hc).1, (dup C hd ha hf).2.1,
    (dup C hc hf ha).2.2.2, (dup C hf hc hd).2.2.1, (dup C ha he hb).1,
    (dup C he ha hf).2.1, (dup C hb hf ha).2.2.2, (dup C hf hb he).2.2.1,
    C.even f hf, C.even e he, C.even d hd]
  abel
