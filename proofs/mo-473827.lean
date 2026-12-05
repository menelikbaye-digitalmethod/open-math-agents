import OMAStatements.S_mo_473827
import Mathlib
open OMA.S_mo_473827
open scoped TensorProduct
theorem OMA.solution : type_of% @OMA.S_mo_473827.main := by
 intro R _ n d
 let Q := q R n d
 let g : Bool × Fin (n-1) → B R n d ⊗[R] B R n d := fun (a,i) => if a then Q (s R n i) ⊗ₜ[R] Q (s R n i) else 0
 let f := FreeAlgebra.lift R g
 have fs (i) : f (s R n i) = Q (s R n i) ⊗ₜ[R] Q (s R n i) := by simp [f,s,g]
 have fe (i) : f (e R n i) = 0 := by simp [f,e,g]
 have H : ∀ ⦃x y⦄, Rel R n d x y → f x = f y := by
  intro x y h
  cases h with
  | inv i =>
    have hh : Q (s R n i) * Q (s R n i) = 1 := by
      rw [← map_mul]; exact (RingQuot.mkAlgHom_rel R (Rel.inv (R:=R) (n:=n) (d:=d) i)).trans (map_one Q)
    rw [map_mul,map_one,fs,Algebra.TensorProduct.tmul_mul_tmul,hh]
    rfl
  | braid i j h =>
    have hh : Q (s R n i) * Q (s R n j) * Q (s R n i) = Q (s R n j) * Q (s R n i) * Q (s R n j) := by
      simp only [← map_mul]; exact RingQuot.mkAlgHom_rel R (Rel.braid (R:=R) (n:=n) (d:=d) i j h)
    simp only [map_mul,fs,Algebra.TensorProduct.tmul_mul_tmul,hh]
  | far a b i j h =>
    cases a <;> cases b
    · change f (e R n i * e R n j) = f (e R n j * e R n i); simp [map_mul,fe]
    · change f (e R n i * s R n j) = f (s R n j * e R n i); simp [map_mul,fe]
    · change f (s R n i * e R n j) = f (e R n j * s R n i); simp [map_mul,fe]
    · have hh : Q (s R n i) * Q (s R n j) = Q (s R n j) * Q (s R n i) := by
        simp only [← map_mul]; exact RingQuot.mkAlgHom_rel R (Rel.far (R:=R) (n:=n) (d:=d) true true i j h)
      change f (s R n i * s R n j) = f (s R n j * s R n i)
      simp only [map_mul,fs,Algebra.TensorProduct.tmul_mul_tmul,hh]
  | _ => simp [map_mul,fe]
 refine ⟨RingQuot.liftAlgHom R ⟨f,H⟩, ?_, ?_⟩ <;> intro i <;> rw [q,RingQuot.liftAlgHom_mkAlgHom_apply]
 · exact fs i
 · exact fe i
