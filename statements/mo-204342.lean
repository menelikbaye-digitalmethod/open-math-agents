import Mathlib
/-! # Action of automorphisms on cohomology with supports
https://mathoverflow.net/questions/204342

We give the counterexample in the principal-ideal Čech model. On the local
scheme of the affine line at the origin the punctured spectrum has ring Q(t).
The complex computing supported structure-sheaf cohomology is
Q[t]_(t) → Q(t) in degrees 0,1. We use fraction representatives: a degree-one
cocycle is p/q, q nonzero, and its difference from another is a boundary iff
it equals a/b with b(0) nonzero. Scaling the parameter by a unit is an
automorphism (inverse scaling by the inverse unit).
-/
namespace OMA.S_mo_204342
open Polynomial
abbrev P := Polynomial ℚ
noncomputable def scale (u : ℚˣ) (p : P) : P := p.comp (C (u : ℚ) * X)
def sameH1 (p q r s : P) : Prop := ∃ a b : P, b.eval 0 ≠ 0 ∧ (p*s-r*q)*b = a*(q*s)
theorem main : ∀ u : ℚˣ,
    (∀ f : P, (scale u f).eval 0 = f.eval 0) →
    ∀ p q : P, q ≠ 0 → scale u q ≠ 0 → sameH1 (scale u p) (scale u q) p q := by sorry
end OMA.S_mo_204342
