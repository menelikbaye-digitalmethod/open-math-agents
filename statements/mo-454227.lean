import Mathlib

/-!
# Rational-node exact quadrature: obstruction in degree three

Source: https://mathoverflow.net/questions/454227
Credit: @jaredwilder

READING CHOICES:
- The source asks for a rational-node/rational-weight exact integration rule for
  all real polynomial coefficients of prescribed degree n, valid on a rational interval,
  using at most 2*floor(n/2) nodes, instead of irrational Gaussian nodes.
- By affine rescaling it suffices to use the explicit rational interval [-1,1].
- Exact integration for all polynomials of degree at most n is equivalent to
  satisfying all n+1 monomial moment identities, since monomials are a basis.
- We state this equivalent system of exact moment equations to avoid redundant
  analytic integration definitions: integral of x^k over [-1,1] is
  2/(k+1) for even k and 0 for odd k.
- Node/weight parameters are rational; nodes need not lie inside [-1,1],
  making the existential predicate even more permissive than the source.
- At most M evaluations is equivalent to exactly M slots allowing zero weights,
  hence we use M=2*floor(n/2), including repeated/unused nodes.
- We restrict n>=2 to avoid the uninformative degree-0 or 1 zero-slot case.
- The theorem's affirmative form claims these rules exist for EVERY such n;
  a faithful disproof is a counterexample for n=3.
-/

namespace OMA.S_mo_454227

theorem main :
    ∀ n : ℕ, 2 ≤ n →
      ∃ nodes weights : Fin (2*(n/2)) → ℚ,
        ∀ k : ℕ, k ≤ n →
          (∑ i : Fin (2*(n/2)), weights i * (nodes i)^k) =
            if Even k then (2:ℚ)/(k+1) else 0 := by
  sorry

end OMA.S_mo_454227
