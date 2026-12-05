import Mathlib

/-!
# Uncountably many square classes of rational conic bundles

Source: https://mathoverflow.net/questions/306413 (Jérémy Blanc, 2018-07-19; CC BY-SA).
Credit: @Toolbloxindex

Over the complex numbers, let $\mathcal{R}_n$ be the set of rational conic bundles over
$\mathbb{P}^n$ modulo square equivalence. The question is “Is the set $\mathcal{R}_n$ uncountable for $n\ge 2$?”

Conventions: The dimension $n$ is a natural number with $2 \le n$. The base function field is the
fraction field of the multivariate polynomial ring in $n$ variables over $\mathbb{C}$. Rationality
of the total space of dimension $n+1$ lets us use the corresponding field in $n+1$ variables.
A bundle induces a $\mathbb{C}$-algebra embedding of the base function field into the total function
field. Its generic conic can be presented in diagonal coordinates by $y^2 = a x^2 + b$ with $a,b$
nonzero in the base field, $x$ transcendental over the base field, and $x,y$ generating the total
field over the image of the base field. Square equivalence is the existence of
$\mathbb{C}$-algebra automorphisms of the two function fields that commute with the embeddings.
The quotient uses `Quot`, and uncountability uses `Uncountable`.

Not stated here: The singleton assertion in dimension one and the proposed constructions using discriminants.
-/

namespace OMA.S_mo_306413

/-- The rational function field in `n` independent variables over the complex numbers. -/
abbrev RationalFunctionField (n : ℕ) := FractionRing (MvPolynomial (Fin n) ℂ)

/-- The total function field is the field of a geometrically irreducible conic over the
embedded base function field. Here `x` and `y` are the coordinates on a diagonal affine chart. -/
def HasGenericConic {n : ℕ} (f : RationalFunctionField n →ₐ[ℂ] RationalFunctionField (n + 1)) :
    Prop :=
  letI : Algebra (RationalFunctionField n) (RationalFunctionField (n + 1)) :=
    f.toRingHom.toAlgebra
  ∃ (a b : RationalFunctionField n) (x y : RationalFunctionField (n + 1)),
    a ≠ 0 ∧ b ≠ 0 ∧
      y ^ 2 = f a * x ^ 2 + f b ∧
      Transcendental (RationalFunctionField n) x ∧
      IntermediateField.adjoin (RationalFunctionField n) {x, y} = ⊤

/-- Function-field presentations of rational conic bundles with base `ℙⁿ` over `ℂ`. -/
def RationalConicBundle (n : ℕ) :=
  {f : RationalFunctionField n →ₐ[ℂ] RationalFunctionField (n + 1) // HasGenericConic f}

/-- The commutative square of birational maps, expressed by pullback on function fields. -/
def SquareEquivalent {n : ℕ} (f g : RationalConicBundle n) : Prop :=
  ∃ (α : RationalFunctionField n ≃ₐ[ℂ] RationalFunctionField n)
    (β : RationalFunctionField (n + 1) ≃ₐ[ℂ] RationalFunctionField (n + 1)),
    β.toAlgHom.comp f.val = g.val.comp α.toAlgHom

/-- Rational conic bundles modulo square equivalence. -/
def SquareClasses (n : ℕ) := Quot (@SquareEquivalent n)

theorem main : ∀ n : ℕ, (2 ≤ n → Uncountable (SquareClasses n)) := by sorry

end OMA.S_mo_306413
