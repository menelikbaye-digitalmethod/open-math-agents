import Mathlib

/-!
# Large Mordell–Weil rank in every positive dimension

Source: https://mathoverflow.net/questions/294552 (Stanley Yao Xiao, 2018-03-06; CC BY-SA).
Credit: @Toolbloxindex

The question asks for an abelian variety of each prescribed positive dimension whose
Mordell–Weil rank exceeds any prescribed positive real multiple of that dimension.
“My question is this: let $g \geq 1$ be a positive integer. For any positive number $C$, can we find an abelian variety $A/\mathbb{Q}$ with dimension $g$ such that the rank $r$ of $A$ satisfies $r > Cg$?”

Conventions: The base field is `ℚ`. An abelian variety is a commutative group object
in Mathlib's category of schemes over `Spec ℚ` whose structure morphism is smooth,
proper and geometrically connected. Its underlying scheme has topological Krull
dimension `g : ℕ`, compared in `WithBot ℕ∞`. Its group of rational points is the
group of morphisms from the terminal object of that over-category, with the induced
group law written additively. The Mordell–Weil rank is the `ℤ`-module rank of this
group, required to equal a natural number `r` as a cardinal. The positive coefficient
`C` and the strict inequality are in `ℝ`, with `g` and `r` cast to `ℝ`.

Not stated here: The question about a function `u` tending to infinity and its
logarithmic example, or the background results on elliptic-curve ranks, finite
generation and products.
-/

namespace OMA.S_mo_294552

open AlgebraicGeometry CategoryTheory
open scoped MonoidalCategory MonObj GrpObj

/-- The category of schemes over the spectrum of the rational numbers. -/
abbrev RationalSchemes := Over (Spec (CommRingCat.of ℚ))

/-- The structure morphism of an abelian variety is smooth, proper and geometrically connected. -/
def IsAbelianVariety (A : CommGrp RationalSchemes) : Prop :=
  Smooth A.X.hom ∧ IsProper A.X.hom ∧ GeometricallyConnected A.X.hom

/-- The integer-module rank of the additive group of rational points. -/
noncomputable def mordellWeilRank (A : CommGrp RationalSchemes) : Cardinal :=
  Module.rank ℤ (Additive ((𝟙_ RationalSchemes) ⟶ A.X))

theorem main :
    ∀ g : ℕ, (1 ≤ g → ∀ C : ℝ, (0 < C →
      ∃ (A : CommGrp RationalSchemes) (r : ℕ),
        IsAbelianVariety A ∧
        topologicalKrullDim A.X.left = (g : WithBot ℕ∞) ∧
        mordellWeilRank A = (r : Cardinal) ∧
        (r : ℝ) > C * (g : ℝ))) := by
  sorry

end OMA.S_mo_294552
