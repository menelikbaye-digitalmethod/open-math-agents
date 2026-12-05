import Mathlib

namespace OMA.S_arxiv_2306_08612

open Polynomial
noncomputable section

structure Standard (K : Type) where
  h : K
  k : K
  μ : K

def Cubic {K : Type} [Field K] (p : Standard K) : Prop :=
  p.μ ≠ 0 ∧ p.μ * p.h ^ 2 ≠ p.k ^ 2

/-- Shape polynomial with the second homogeneous coordinate set to one. -/
def shape {K : Type} [Field K] (μ : K) : K[X] :=
  X ^ 2 - C μ

/-- Position polynomial after translating the center to the origin. -/
def position {K : Type} [Field K] (p : Standard K) : K[X] :=
  C p.h * X ^ 3 + C (3 * p.k) * X ^ 2 + C (3 * p.μ * p.h) * X + C (p.μ * p.k)

def shapeAt {K : Type} [Field K] (μ : K) (x y : K[X]) : K[X] :=
  x ^ 2 - C μ * y ^ 2

def positionAt {K : Type} [Field K] (p : Standard K) (x y : K[X]) : K[X] :=
  C p.h * (x ^ 3 + C (3*p.μ) * x * y ^ 2) +
    C p.k * (C 3 * x ^ 2 * y + C p.μ * y ^ 3)

/-- Affine equivalence in the centered dual representation of Theorem 3.3,
Corollary 3.4, and Lemma 5.2. Affine equivalences send the center to the center.
They therefore act by an invertible linear substitution on the two centered
direction coordinates. Equality here is formal homogeneous polynomial equality.
Setting the second coordinate to one preserves all coefficients in each degree. -/
def AffineEquivalent {K : Type} [Field K] (p q : Standard K) : Prop :=
  ∃ a b c d l : K, a*d-b*c ≠ 0 ∧ l ≠ 0 ∧
    shapeAt q.μ (C a*X+C b) (C c*X+C d) = C l * shape p.μ ∧
    positionAt q (C a*X+C b) (C c*X+C d) = C l * position p

def norm {K : Type} [Field K] (μ a c : K) : K := a^2-μ*c^2
def cubeFirst {K : Type} [Field K] (μ a c : K) : K := a^3+3*μ*a*c^2
def cubeSecond {K : Type} [Field K] (μ a c : K) : K := 3*a^2*c+μ*c^3

/--
Question 8.8 of arXiv:2306.08612. Two cubic standard forms are equivalent
exactly under the following arithmetic criterion. The square-class equation
compares the quadratic shape parameters. The remaining two equations are the
coordinate equations for multiplication by a cube divided by its quadratic norm,
with the optional conjugation represented by the sign of the square root.
-/
theorem main :
    ∀ (K : Type) [Field K] (_ : (2 : K) ≠ 0) (p q : Standard K),
      Cubic p → Cubic q →
      (AffineEquivalent p q ↔
        ∃ s a c : K, p.μ = q.μ*s^2 ∧ norm q.μ a c ≠ 0 ∧
          norm q.μ a c * p.h = q.h * cubeFirst q.μ a c + q.k * cubeSecond q.μ a c ∧
          norm q.μ a c * p.k =
            s * (q.μ*q.h * cubeSecond q.μ a c + q.k * cubeFirst q.μ a c)) := by
  sorry

end

end OMA.S_arxiv_2306_08612
