import Mathlib

/-!
# Subpolynomial counts of integer points on Weierstrass curves

Source: https://mathoverflow.net/questions/336138 (Hollis Williams, 2019-07-14; CC BY-SA).
Credit: @Toolbloxindex

For a family of integral Weierstrass equations defining elliptic curves, suppose
all five coefficients have subpolynomial magnitude in the box parameter $M$.
Is it true that the number of integer points $(x,y) \in [0,M] \times [0,M]$ on $E$ is $M^{o(1)}$?

Conventions: $M$ tends to infinity through the natural numbers. The curve may
vary with $M$. A nonnegative quantity is bounded by $M^{o(1)}$ when, for every
positive real exponent $\varepsilon$, it is eventually at most $M^\varepsilon$.
Coefficient magnitudes are tested by their maximum. A Mathlib
`WeierstrassCurve ℤ` with nonzero discriminant represents the given integral
model of an elliptic curve over $\mathbb{Q}$. Count distinct affine integer
coordinate pairs satisfying Mathlib's Weierstrass equation. Each coordinate
is enumerated by the naturals from $0$ through $M$, cast to integers.

Not stated here: the paper's other two open problems and the request for references or progress.
-/

namespace OMA.S_mo_336138

/-- The subpolynomial upper bound with respect to the box parameter. -/
def subpolynomial (f : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, (0 < ε → ∀ᶠ M : ℕ in Filter.atTop, f M ≤ (M : ℝ) ^ ε)

/-- The maximum absolute value of the five integral Weierstrass coefficients. -/
def coefficientHeight (E : WeierstrassCurve ℤ) : ℕ :=
  ({E.a₁, E.a₂, E.a₃, E.a₄, E.a₆} : Finset ℤ).sup Int.natAbs

/-- The number of affine integer points of the given model in the closed box. -/
def boxPointCount (E : WeierstrassCurve ℤ) (M : ℕ) : ℕ :=
  let coordinates := Finset.range (M + 1)
  letI (x y : ℤ) : Decidable (E.toAffine.Equation x y) :=
    decidable_of_iff _ (WeierstrassCurve.Affine.equation_iff x y).symm
  ((coordinates ×ˢ coordinates).filter fun p => E.toAffine.Equation (p.1 : ℤ) (p.2 : ℤ)).card

theorem main :
    ∀ E : ℕ → WeierstrassCurve ℤ,
      ((∀ M : ℕ, (E M).Δ ≠ 0) →
        (subpolynomial (fun M => (coefficientHeight (E M) : ℝ)) →
          subpolynomial (fun M => (boxPointCount (E M) M : ℝ)))) := by sorry

end OMA.S_mo_336138
