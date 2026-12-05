import Mathlib

/-! # Iterating exact triangles (particularly in Floer homology)
Source: https://mathoverflow.net/questions/429546

The algebraic determination question for a two-step iteration: given the square
on the four input homology groups and even the two first-stage exact triangles,
do all compatible exact-triangle iterations give final groups of the same dimension?
-/

namespace OMA.S_mo_429546

structure Triangle (A B C : Type) [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C] where
  f : A →ₗ[ℂ] B
  g : B →ₗ[ℂ] C
  h : C →ₗ[ℂ] A
  fg : Function.Exact f g
  gh : Function.Exact g h
  hf : Function.Exact h f

 theorem main :
    ∀ (A B C D X Y U V : Type)
      [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
      [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
      [AddCommGroup C] [Module ℂ C] [FiniteDimensional ℂ C]
      [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D]
      [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
      [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
      [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
      [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
    ∀ (T : Triangle A B X) (S : Triangle C D Y)
      (a : A →ₗ[ℂ] C) (b : B →ₗ[ℂ] D)
      (P : Triangle X Y U) (Q : Triangle X Y V),
      b.comp T.f = S.f.comp a →
      P.f.comp T.g = S.g.comp b → S.h.comp P.f = a.comp T.h →
      Q.f.comp T.g = S.g.comp b → S.h.comp Q.f = a.comp T.h →
      Module.finrank ℂ U = Module.finrank ℂ V := by
  sorry

end OMA.S_mo_429546
