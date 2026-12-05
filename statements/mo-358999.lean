import Mathlib

/-!
# For what kind of C* algebra A every normal element y in A has a normal lift for every given
# surjective C* morphism phi : B -> A (the sub-question on matrix algebras)

Source: https://mathoverflow.net/questions/358999
Credit: @xor2k

The question (MathOverflow 358999) reads, in full:
  Is there a terminology for the following property of $C^*$ algebra $A$:
    For every $C^*$ algebra $B$ and  surjective $C^*$ morphism $\phi: B\to A$, every normal
    element $y\in A$ admits a normal element $b\in B$ with $\phi(b)=y$
  I learned from $BDF$ theory that the Calkin algebra does not satisfy this property.
  What is an example of an infinite dimensional algebra with this property? What is a simple
  infinite dimensional algebra with this property?Does matrix algebra satisfy that? Is this
  property preserved by tensor product?(any tensor product you whish to choose),

What is stated: the answer YES to the one precise yes-or-no question of the post,
  Does matrix algebra satisfy that?
that is, the displayed property for A = M_n(C), the algebra of complex n x n matrices, for
every n: for every C*-algebra B and every surjective *-homomorphism phi from B onto M_n(C),
every normal matrix y is the image of a normal element b of B.

What is not stated, and why: the request for a terminology (a request for a name, not a
claim); the requests for an infinite dimensional example and for a simple infinite dimensional
example (requests for examples without a stated candidate); the question about tensor products
(no tensor product and no precise claim is fixed, and it is not settled here). The remark on
the Calkin algebra is something the asker already knows and is not a target.

Reading choices:
* Matrix algebra: `Matrix (Fin n) (Fin n) ℂ` for an arbitrary natural number n, with the
  conjugate transpose as its star operation (the star of Mathlib on matrices). For n = 0 this
  is the zero algebra and the claim is trivial there; the content is n at least 1.
* C*-algebra B: an arbitrary complex C*-algebra in the sense of Mathlib, not assumed to have a
  unit (`NonUnitalCStarAlgebra B`), in an arbitrary universe. A C*-algebra with a unit is an
  instance of this class, so the statement contains the unital case.
* C* morphism: a *-homomorphism, that is a map that is linear over the complex numbers,
  multiplicative and star preserving (`B →⋆ₙₐ[ℂ] Matrix (Fin n) (Fin n) ℂ`); it is not required
  to preserve a unit, so a unital *-homomorphism of unital C*-algebras is a special case. No
  continuity is required, since a *-homomorphism between C*-algebras is automatically
  continuous; for the same reason no norm on the matrix algebra occurs in the statement (the
  matrix algebra has exactly one C*-norm, and the property only involves the *-algebra
  structure of the target).
* Surjective: `Function.Surjective φ`.
* Normal element: an element that commutes with its star (`IsStarNormal`).

Where it is settled: in the data dump of April 2024 the page has no answer; later answers and
edits were not seen. The proof is the standard argument: a normal matrix y has finite spectrum,
so y = p(s) for a self-adjoint matrix s = q(y) and complex polynomials p, q with p(0) = 0
(q maps the spectrum together with 0 injectively into the real line and sends 0 to 0, p maps
the values back); s has a self-adjoint lift t (the self-adjoint part of any lift), and b = p(t),
formed by the continuous functional calculus of B, is normal and is mapped to p(s) = y. The
same argument works for every normal element with finite spectrum of any unital C*-algebra in
place of M_n(C), in particular for every finite dimensional C*-algebra.
-/

namespace OMA.S_mo_358999

universe u

/-- The matrix algebra M_n(C) has the lifting property of the question: for every C*-algebra
`B` and every surjective *-homomorphism `φ` from `B` onto the complex `n × n` matrices, every
normal matrix `y` has a normal preimage `b` in `B`. -/
theorem main : ∀ (n : ℕ) (B : Type u) [NonUnitalCStarAlgebra B]
    (φ : B →⋆ₙₐ[ℂ] Matrix (Fin n) (Fin n) ℂ), Function.Surjective φ →
    ∀ y : Matrix (Fin n) (Fin n) ℂ, IsStarNormal y → ∃ b : B, IsStarNormal b ∧ φ b = y := by
  sorry

end OMA.S_mo_358999
