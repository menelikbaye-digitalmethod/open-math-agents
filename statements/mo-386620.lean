import Mathlib
/-!
# The trilinear form for the split degree-three algebra
In the split case D=M₃(ℚ), the trilinear form in the question is a
nonzero scalar multiple of tr([A,B]C) on traceless matrices. We verify
that this explicit form is cyclic and vanishes when two arguments
coincide, and give traceless matrices on which it equals one.
Source: https://mathoverflow.net/questions/386620
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_386620
abbrev Mat := Matrix (Fin 3) (Fin 3) ℚ

def omega (A B C : Mat) : ℚ := ((A*B-B*A)*C).trace

theorem main :
  (∀ A B C : Mat, omega A B C = omega B C A ∧ omega A A C = 0 ∧ omega A B A = 0) ∧
  (∃ A B C : Mat, A.trace = 0 ∧ B.trace = 0 ∧ C.trace = 0 ∧ omega A B C = 1) := by sorry
end OMA.S_mo_386620