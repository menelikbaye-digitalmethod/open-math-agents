import Mathlib

/-!
# Deciding whether a polynomial ODE has an entire solution

Source: https://mathoverflow.net/questions/21619
Credit: @matteson

This states the affirmative answer to the source's decision-procedure question:
one terminating algorithm decides entirety for every positive order and every
polynomial with rational coefficients, with all initial derivatives zero.
It does not assert that every such solution is entire. Existence of an entire
solution of the IVP is equivalent to entire continuation of its unique local
holomorphic germ (analytic ODE uniqueness and the identity theorem).

The input is a finite list of rational monomials, together with the order n.
A coefficient is an integer numerator and a positive natural denominator;
the exponent list has length n+1, in the order z,f,f',...,f^(n-1).
These codes represent every rational polynomial, including zero, constants,
and polynomials with repeated monomials. No degree or order bound is imposed.
`Computable` uses Mathlib's standard primitive encodings of naturals, integers,
lists, products, and booleans. Thus the finite decision procedure is genuinely
computable, rather than merely a classical `Decidable` instance for a predicate
of complex functions. Behavior on invalid input codes is unrestricted.

The source's separate comment about nowhere density of entire-solvable equations
is not part of this decision-procedure question.
-/

namespace OMA.S_mo_21619

/-- Numerator, denominator, and the finite list of exponents of one monomial. -/
abbrev TermCode := ℤ × (ℕ × List ℕ)

/-- Order of the ODE and a finite sum of rational monomials. -/
abbrev Input := ℕ × List TermCode

/-- Positive order and well-formed rational monomials in exactly n+1 variables. -/
def Valid (p : Input) : Prop :=
  0 < p.1 ∧ ∀ term ∈ p.2, 0 < term.2.1 ∧ term.2.2.length = p.1 + 1

/-- Decode the finite input into Mathlib's multivariate polynomial type. -/
noncomputable def polynomial (p : Input) : MvPolynomial ℕ ℚ :=
  (p.2.map fun term =>
    MvPolynomial.C ((term.1 : ℚ) / (term.2.1 : ℚ)) *
      (term.2.2.zipIdx.map fun ei => MvPolynomial.X ei.2 ^ ei.1).prod).sum

/-- The explicit right hand side evaluated on the jet of f at z. -/
noncomputable def rhs (p : Input) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  MvPolynomial.eval₂ (algebraMap ℚ ℂ)
    (fun j => if j = 0 then z else iteratedDeriv (j - 1) f z) (polynomial p)

/-- An entire solution with precisely the zero initial data in the question. -/
def HasEntireSolution (p : Input) : Prop :=
  ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
    (∀ z : ℂ, iteratedDeriv p.1 f z = rhs p f z) ∧
    ∀ k : ℕ, k < p.1 → iteratedDeriv k f 0 = 0

theorem main :
    ∃ decideEntire : Input → Bool,
      Computable decideEntire ∧
      ∀ p : Input, Valid p →
        (decideEntire p = true ↔ HasEntireSolution p) := by
  sorry

end OMA.S_mo_21619
