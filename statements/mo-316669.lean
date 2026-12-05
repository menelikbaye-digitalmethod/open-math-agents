import Mathlib

/-! # What is known about the Hopf map for quadratic field extensions?
https://mathoverflow.net/questions/316669

In first-column coordinates a special unitary matrix has columns
`(z,w)` and `(-s w,s z)`. A traceless Hermitian matrix is recorded by
its top left and top right entries. We describe the exact image on field points.
-/
namespace OMA.S_mo_316669

def normVal {F E : Type*} [Field F] [Field E] [Algebra F E]
    (s : E ≃ₐ[F] E) (z : E) : E := z * s z

def hopf {F E : Type*} [Field F] [Field E] [Algebra F E]
    (s : E ≃ₐ[F] E) (p : {p : E × E // normVal s p.1 + normVal s p.2 = 1}) : E × E :=
  (normVal s p.val.1 - normVal s p.val.2, 2 * p.val.1 * s p.val.2)

theorem main : ∀ (F E : Type*) [Field F] [Field E] [Algebra F E],
    Module.finrank F E = 2 → (2 : E) ≠ 0 → ∀ (s : E ≃ₐ[F] E),
    s ≠ 1 → Function.Involutive s →
    Set.range (hopf s) = {p : E × E | s p.1 = p.1 ∧
      p.1 ^ 2 + normVal s p.2 = 1 ∧ ∃ u : E, normVal s u = (1 + p.1) / 2} := by sorry

end OMA.S_mo_316669
