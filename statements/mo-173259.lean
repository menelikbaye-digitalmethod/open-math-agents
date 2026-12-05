import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Nonunique Tutte interpolation from two hyperbolas and algebraic points

Source: https://mathoverflow.net/questions/173259 (joro, question 2).

The Tutte polynomial of a chain of k squares joined by bridges is
x^(k−1) (x+x²+x³+y)^k. This formula follows from the cycle, bridge and
one-vertex-sum rules. The theorem uses the explicit polynomial, in
the iterated polynomial ring ℤ[x][y].

Suppose the sampling set lies on a nonzero integer polynomial D.
The statement constructs a different polynomial with nonnegative
coefficients and the same support, differing by a monomial times D.
For the two hyperbolas in the question, D includes the two defining
factors. Each additional algebraic evaluation point can be included
by a nonzero factor in x alone that vanishes at its first coordinate.

The first clause is the complementary uniqueness criterion when the
degree in y is at most one.
-/

namespace OMA.S_mo_173259

open Polynomial

abbrev Bivariate := Polynomial (Polynomial ℤ)

noncomputable def xyCoeff (p : Bivariate) (i j : ℕ) : ℤ := (p.coeff j).coeff i

noncomputable def squareChain (k : ℕ) : Bivariate :=
  C ((X : Polynomial ℤ) ^ (k - 1)) *
    (X + C ((X : Polynomial ℤ) + X ^ 2 + X ^ 3)) ^ k

def LinearY (p : Bivariate) : Prop :=
  ∃ p₀ p₁ : Polynomial ℤ, p = C p₀ + C p₁ * X

noncomputable def specializeX (p : Bivariate) (x : ℚ) (y : ℚ) : ℚ :=
  p.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℚ) x) y

theorem main :
    (∀ P Q : Bivariate, LinearY P → LinearY Q →
      (∀ x : ℚ, x ≠ 1 →
        specializeX P x (1 + 1 / (x - 1)) = specializeX Q x (1 + 1 / (x - 1)) ∧
        specializeX P x (1 + 2 / (x - 1)) = specializeX Q x (1 + 2 / (x - 1))) →
      P = Q) ∧
    ∀ D : Bivariate, D ≠ 0 → ∃ bound : ℕ, ∀ k ≥ bound,
      ∃ Q : Bivariate, Q ≠ squareChain k ∧
        (∀ i j, 0 ≤ xyCoeff Q i j) ∧
        (∀ i j, xyCoeff Q i j = 0 ↔ xyCoeff (squareChain k) i j = 0) ∧
        Q - squareChain k = C ((X : Polynomial ℤ) ^ (2 * k - 1)) * (X * D) := by
  sorry

end OMA.S_mo_173259
