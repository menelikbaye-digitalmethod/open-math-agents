import Mathlib
/-! # Does integration induce a Kan fibration between the mapping spaces?
https://mathoverflow.net/questions/439692

A failed one-dimensional horn, in coordinates for A = Q[x,dx], B = Q.
A normalized interval cochain has two vertex coordinates in degree zero
and one edge coordinate in degree one; its differential is right minus left.
A CDGA vertex is specified by the scalar image of x. A CDGA interval map
is specified by the polynomial image q(t) of x (dx must map to dq).
Integration of a zero-form at a vertex is evaluation there. Thus a lift
would in particular realize both vertex coordinates by substitution.
-/
namespace OMA.S_mo_439692
abbrev P := Polynomial ℚ
structure CochainEdge where
  left : P →ₗ[ℚ] ℚ
  right : P →ₗ[ℚ] ℚ
  edge : P →ₗ[ℚ] ℚ
  commutes : ∀ p, edge (Polynomial.derivative p) = right p - left p

/-- There is a base edge with a prescribed CDGA source vertex but no lift,
indeed not even a polynomial path matching its integrated vertex data. -/
theorem main : ∃ (a : ℚ) (e : CochainEdge),
    (∀ p, e.left p = p.eval a) ∧
    ¬ ∃ q : P, q.eval 0 = a ∧ ∀ p : P, e.right p = p.eval (q.eval 1) := by sorry
end OMA.S_mo_439692
