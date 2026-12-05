import Mathlib
/-! # Cohomology of a hypersurface in a projective bundle
https://mathoverflow.net/questions/98592

Counterexample to unconditional Lefschetz comparison, already in degree zero.
Take the trivial projective line bundle over the complex projective line (the
Riemann sphere, modeled by the one-point compactification of ℂ). The divisor
of the binary quadratic X(X-Z) is the disjoint union of the zero and one
sections. This is smooth, of class 2H. In degree zero integral cohomology
is the group of locally constant integer-valued functions. Restriction is
not surjective, although the hypersurface has complex dimension one.
-/
namespace OMA.S_mo_98592
abbrev P := OnePoint ℂ
abbrev Y := {x : P × P // x.2 = ((0 : ℂ) : P) ∨ x.2 = ((1 : ℂ) : P)}
theorem main : ¬ Function.Surjective (fun f : C(P × P, ℤ) => f.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(Y, P × P))) := by sorry
end OMA.S_mo_98592
