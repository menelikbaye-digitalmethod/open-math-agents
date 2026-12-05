import Mathlib

/-!
# Similarity in Navier-Stokes equation and convolution in finite abelian groups?

Source: https://mathoverflow.net/questions/412889
Credit: @zaileron

The post fixes a finite abelian group G and a vector of variables X = (x_s) indexed by G,
and defines for g in G

  tau_g(X) = (1/|G|) * sum over irreducible characters chi of chi(-g) * exp(sum_s chi(s) x_s).

It then claims (the equality marked with an exclamation sign in the post) the convolution
identity sum_{g in G} tau_g(X) * tau_{h-g}(X) = tau_h(2X) for every h in G.

Formalization: G is a finite additive commutative group, X : G → ℂ (complex values of the
variables), and the irreducible characters of G are the additive characters AddChar G ℂ
(for a finite abelian group every irreducible complex representation is one-dimensional,
so these are exactly the characters in the post). The definition tau below is the post's
tau_g(X), with 1/|G| the complex reciprocal of the cardinality. The theorem main states the
convolution identity for all X and h, where 2X is the vector s ↦ 2 * X s.

Not formalized: the partial derivative remark (d tau_g / d x_h = tau_{g-h}), and the actual
question, which asks whether this viewpoint says anything new about the Navier-Stokes
equations (an open-ended question with no precise mathematical statement).

The post says the identity follows as in a linked MathOverflow answer, so it is a claim the
post already regards as proved. Proving `main` checks it; it does not answer the question.

Formalization: AI-generated with Claude Code (model claude-opus-5-5), submitted by @zaileron.
-/

namespace OMA.S_mo_412889

/-- The post's tau_g(X) for a finite abelian group G. -/
noncomputable def tau {G : Type*} [AddCommGroup G] [Fintype G] (g : G) (X : G → ℂ) : ℂ :=
  (1 / (Fintype.card G : ℂ)) * ∑ χ : AddChar G ℂ, χ (-g) * Complex.exp (∑ s, χ s * X s)

theorem main :
    ∀ {G : Type*} [AddCommGroup G] [Fintype G] (X : G → ℂ) (h : G),
      ∑ g, tau g X * tau (h - g) X = tau h (fun s => 2 * X s) := by
  sorry

end OMA.S_mo_412889
