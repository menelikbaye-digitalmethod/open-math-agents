import Mathlib
/-! # Invariant theory of SL₂: the natural representation
Source: https://mathoverflow.net/questions/158677
This answers the specific-example alternative in the question, taking W = V = S¹V.
For every algebraically closed field of positive characteristic the invariant
polynomials are exactly constants. Consequently the invariant algebra is k,
with empty minimal algebra-generator family and empty generator-degree multiset,
as in characteristic zero. Invariance is expressed using all determinant-one
matrices acting on column vectors; over this infinite field polynomial functions
identify with polynomials.
-/
namespace OMA.S_mo_158677
theorem main : ∀ (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p],
  ∀ f : MvPolynomial (Fin 2) k,
  (∀ A : Matrix (Fin 2) (Fin 2) k, A.det = 1 → ∀ v : Fin 2 → k,
    MvPolynomial.eval (A.mulVec v) f = MvPolynomial.eval v f) ↔
  ∃ c : k, f = MvPolynomial.C c := by sorry
end OMA.S_mo_158677
