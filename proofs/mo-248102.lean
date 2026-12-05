import OMAStatements.S_mo_248102
import Mathlib
open Polynomial
private theorem parametrize (F : Type) [Field F] [CharP F 2] (t s : F) (hs : s^2=t^3) (hd : t^2+t^3*s ≠ 0) :
 ∃ (a b : Polynomial F) (h : MvPolynomial (Fin 2) F),
 b^2+C (t^3)*b=a^4+C (t^2)*a+C t ∧ b+a^2+C s*a=X ∧
 aeval (MvPolynomial.X 1+MvPolynomial.X 0^2+MvPolynomial.C s*MvPolynomial.X 0) a - MvPolynomial.X 0 = h*(MvPolynomial.X 1^2+MvPolynomial.C (t^3)*MvPolynomial.X 1-(MvPolynomial.X 0^4+MvPolynomial.C (t^2)*MvPolynomial.X 0+MvPolynomial.C t)) := by
 let d := t^2+t^3*s
 let a : Polynomial F := C d⁻¹*(X^2+C (t^3)*X+C t)
 let b := X+a^2+C s*a
 have h2 : (2 : Polynomial F) = 0 := CharP.cast_eq_zero _ 2
 have h2' : (2 : MvPolynomial (Fin 2) F) = 0 := CharP.cast_eq_zero _ 2
 refine ⟨a,b,MvPolynomial.C d⁻¹, ?_, ?_, ?_⟩
 · have ha : C d*a = X^2+C (t^3)*X+C t := by dsimp only [a]; rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hd, map_one, one_mul]
   have hh := congrArg (C : F → Polynomial F) hs
   simp only [map_pow] at hh
   have he : C d = C t^2+C t^3*C s := by simp [d]
   rw [he] at ha
   dsimp only [b]
   simp only [map_pow]
   linear_combination (norm := skip) -ha + a^2*hh
   ring_nf
   simp [h2]
 · dsimp only [b]; ring_nf; simp [h2]
 · dsimp only [a]
   simp only [map_mul, map_add, map_pow, aeval_C, aeval_X]
   let x : MvPolynomial (Fin 2) F := MvPolynomial.X 0
   have hh := congrArg (MvPolynomial.C (σ := Fin 2) : F → MvPolynomial (Fin 2) F) hs
   simp only [map_pow] at hh
   have he : MvPolynomial.C (σ := Fin 2) d⁻¹ * (MvPolynomial.C t^2+MvPolynomial.C t^3*MvPolynomial.C s) = 1 := by rw [← map_pow, ← map_pow, ← map_mul, ← map_add, ← map_mul]; simp [d, hd]
   linear_combination (norm := skip) x*he + MvPolynomial.C d⁻¹*x^2*hh
   dsimp [x]
   ring_nf
   simp [h2']
theorem OMA.solution : type_of% @OMA.S_mo_248102.main := by
  intro k _ _ _
  let F := AlgebraicClosure (RatFunc k)
  let t : F := algebraMap (RatFunc k) F RatFunc.X
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (t^3) (show 0 < 2 by decide)
  have ht : Transcendental k t := (transcendental_algebraMap_iff (algebraMap (RatFunc k) F).injective).mpr RatFunc.transcendental_X
  have hd : t^2+t^3*s ≠ 0 := by
    intro e
    have et : t^4 = t^9 := by
      linear_combination (norm := skip) (t^2-t^3*s)*e + t^6*hs
      ring
    have hh := (transcendental_iff.mp ht) (X^4-X^9 : Polynomial k) (by simpa using sub_eq_zero.mpr et)
    have := congrArg (fun p : Polynomial k => p.coeff 4) hh
    simp at this
  obtain ⟨a,b,h,h₁,h₂,h₃⟩ := parametrize F t s hs hd
  exact ⟨a,b,s,h,h₁,h₂,h₃⟩
