import Mathlib

/-!
# Prime values of binary quadratic polynomials in the positive quadrant

Source: https://mathoverflow.net/questions/475058
Hypotheses: Iwaniec, Acta Arith. 24 (1974), Theorem 1(i), p. 435;
https://i.sstatic.net/nU7QR5PN.png reproduces the cited theorem.
Question by Markiff, CC BY-SA. Formalization: @brentglasgow.
The nested polynomial ring is the standard presentation of Q[x,y].
Essential dependence on two variables means independence of the two
partial derivatives over Q. The conclusion is the universal affirmative
reading asked about in the source, without an added quadrant hypothesis.
-/

-- uses note #549066
namespace OMA.S_mo_475058

structure BinaryQuadratic where
  a : ℤ
  b : ℤ
  c : ℤ
  e : ℤ
  f : ℤ
  g : ℤ

def BinaryQuadratic.eval (P : BinaryQuadratic) (x y : ℤ) : ℤ :=
  P.a * x ^ 2 + P.b * x * y + P.c * y ^ 2 + P.e * x + P.f * y + P.g

/-- Outer variable x, coefficient-ring variable y. -/
noncomputable def BinaryQuadratic.polynomial (P : BinaryQuadratic) : Polynomial (Polynomial ℚ) :=
  Polynomial.C (Polynomial.C (P.a : ℚ)) * Polynomial.X ^ 2 +
  Polynomial.C (Polynomial.C (P.b : ℚ) * Polynomial.X + Polynomial.C (P.e : ℚ)) *
    Polynomial.X +
  Polynomial.C (Polynomial.C (P.c : ℚ) * Polynomial.X ^ 2 +
    Polynomial.C (P.f : ℚ) * Polynomial.X + Polynomial.C (P.g : ℚ))

def BinaryQuadratic.degreeTwo (P : BinaryQuadratic) : Prop :=
  P.a ≠ 0 ∨ P.b ≠ 0 ∨ P.c ≠ 0

def BinaryQuadratic.primitive (P : BinaryQuadratic) : Prop :=
  ∀ d : ℕ, d ∣ P.a.natAbs → d ∣ P.b.natAbs → d ∣ P.c.natAbs →
    d ∣ P.e.natAbs → d ∣ P.f.natAbs → d ∣ P.g.natAbs → d = 1

def BinaryQuadratic.essentiallyBivariate (P : BinaryQuadratic) : Prop :=
  ∀ u v : ℚ,
    2 * (P.a : ℚ) * u + (P.b : ℚ) * v = 0 →
    (P.b : ℚ) * u + 2 * (P.c : ℚ) * v = 0 →
    (P.e : ℚ) * u + (P.f : ℚ) * v = 0 → u = 0 ∧ v = 0

def BinaryQuadratic.smallDiscriminant (P : BinaryQuadratic) : ℤ :=
  P.b ^ 2 - 4 * P.a * P.c

def BinaryQuadratic.largeDiscriminant (P : BinaryQuadratic) : ℤ :=
  P.a * P.f ^ 2 - P.b * P.e * P.f + P.c * P.e ^ 2 + P.smallDiscriminant * P.g

def BinaryQuadratic.iwaniecCaseOne (P : BinaryQuadratic) : Prop :=
  P.degreeTwo ∧ P.primitive ∧ Irreducible P.polynomial ∧
    (∀ bound : ℕ, ∃ x y : ℤ, (bound : ℤ) < P.eval x y ∧ Odd (P.eval x y)) ∧
    P.essentiallyBivariate ∧
    (P.largeDiscriminant = 0 ∨ ∃ s : ℤ, P.smallDiscriminant = s ^ 2)

theorem main :
    ∀ P : BinaryQuadratic, P.iwaniecCaseOne →
    ∀ bound : ℕ, ∃ p : ℕ, bound < p ∧ p.Prime ∧
      ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ P.eval x y = (p : ℤ) := by
  sorry

end OMA.S_mo_475058