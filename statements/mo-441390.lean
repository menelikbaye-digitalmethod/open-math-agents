import Mathlib
/-!
# Trace identities for two-dimensional representations
For A,B in SL₂ the identity tr(AB)+tr(AB⁻¹)=tr(A)tr(B) and the
specialization tr(A²)=tr(A)²−2 provide basic constraints on the
characters discussed in the question. We write the inverse of B explicitly
as its adjugate, valid because det B=1.
Source: https://mathoverflow.net/questions/441390
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_441390

theorem main : ∀ a b c d e f g h : ℝ, a*d-b*c=1 → e*h-f*g=1 →
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![a,b;c,d]
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![e,f;g,h]
  let Binv : Matrix (Fin 2) (Fin 2) ℝ := !![h,-f;-g,e]
  (A*B).trace + (A*Binv).trace = A.trace*B.trace ∧
  (A*A).trace = A.trace^2-2 ∧ B*Binv = 1 := by sorry
end OMA.S_mo_441390