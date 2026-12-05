import Mathlib
/-! # Do subvarieties naturally map to the Hilbert scheme of points?
https://mathoverflow.net/questions/301866

Local-frame description of the affine Hilbert functor: a finite flat length-three
quotient near the vertex has a vector bundle frame, giving surjective linear
fiber maps on polynomials with continuous values on every polynomial.
We test extension on the normal quadric cone xy=z² at order two.
-/
namespace OMA.S_mo_301866
open MvPolynomial
abbrev E := Fin 3 → ℂ
abbrev R := MvPolynomial (Fin 3) ℂ
def cone (p : E) : Prop := p 0 * p 1 = p 2 ^ 2
noncomputable def q : R := X 0 * X 1 - X 2 ^ 2
noncomputable def fat (p : E) : Ideal R :=
  Ideal.span {q} ⊔ (RingHom.ker (aeval p : R →ₐ[ℂ] ℂ).toRingHom)^2

theorem main : ∃ (U : Set E), IsOpen U ∧ 0 ∈ U ∧
    ∃ F : E → R →ₗ[ℂ] E,
      (∀ f, ContinuousWithinAt (fun p => F p f) (U ∩ {p | cone p}) 0) ∧
      Function.Surjective (F 0) ∧ (∀ f g, F 0 f = 0 → F 0 (f*g) = 0) ∧
      (∀ p ∈ U, cone p → p ≠ 0 → ∀ f, F p f = 0 ↔ f ∈ fat p) := by sorry
end OMA.S_mo_301866
