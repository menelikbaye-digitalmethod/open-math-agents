import Mathlib

/-!
# Orders of the points above `±λⁿ` on a Legendre curve over `\bar F_p` (MathOverflow 484620)

Source: https://mathoverflow.net/questions/484620

Setting of the question. Let `p ≠ 2` be a prime, `E` an elliptic curve over `\bar F_p` given by
`y^2 = x (x - 1) (x - λ)`, and `f : E → ℙ¹` the double covering ramified over `0, 1, ∞, λ`
(the `x`-coordinate map). The asker wants some information on the orders of the points of
`f⁻¹(±λⁿ)`, `n ∈ ℕ`, and gives as an example the yes/no question whether every point of
`f⁻¹(±λⁿ)` has order prime to `p` when `E` is ordinary.

The first sentence of the question is open-ended. This file formalizes its only precise claim, the
example: for every odd prime `p`, every `λ ∈ \bar F_p` with `E_λ` an ordinary elliptic curve, every
`n ∈ ℕ` and every point `P` with `f(P) = λⁿ` or `f(P) = -λⁿ`, the order of `P` is prime to `p`.
The claim is stated in the affirmative, as it is asked.

Conventions.
* `p` is an odd prime (`[Fact p.Prime]` and `p ≠ 2`); `\bar F_p` is `AlgebraicClosure (ZMod p)`.
* The parameter is called `lam` (`λ` is a Lean keyword). It is any element of `\bar F_p` with
  `lam ≠ 0` and `lam ≠ 1`. For `p ≠ 2` these are exactly the values for which `y^2 = x (x-1) (x-lam)`
  is nonsingular (the discriminant is `16 lam^2 (lam-1)^2`), i.e. for which `E` is an elliptic curve.
  Since the question puts `E` over `\bar F_p`, `lam` is not required to lie in `F_p`.
* `legendre lam` is the Mathlib `WeierstrassCurve` with `a₁ = a₃ = a₆ = 0`, `a₂ = -(1 + lam)`,
  `a₄ = lam`, whose equation `y^2 = x^3 - (1 + lam) x^2 + lam x` is `y^2 = x (x-1) (x-lam)`.
  `E(\bar F_p)` is `(legendre lam).toAffine.Point`, Mathlib's group of nonsingular points (the point
  at infinity is `0`), and the order of a point is `addOrderOf`. Every point of `E(\bar F_p)` has
  finite order (`\bar F_p` is a union of finite fields), so `addOrderOf` is never its junk value `0`.
* `f` is the `x`-coordinate map. Mathlib's `WeierstrassCurve.Affine.Point.xRep` sends the point at
  infinity to `![1, 0]` and an affine point `(x, y)` to `![x, 1]`, the homogeneous coordinates of
  `f(P) ∈ ℙ¹`. Hence `f⁻¹(a)`, for a finite `a`, is `{P | P.xRep = ![a, 1]}`, and the points of
  `f⁻¹(±λⁿ)` are those `P` with `P.xRep = ![lam ^ n, 1]` or `P.xRep = ![-(lam ^ n), 1]`.
* `n : ℕ` ranges over all natural numbers, `0` included (`n = 0` gives the fibres over `±1`). If `ℕ`
  is read as starting at `1`, the claim only becomes weaker (fewer instances).
* Ordinary: `IsOrdinary p E` says that `E(\bar F_p)` has a nonzero point killed by `p`, i.e.
  `E[p](\bar F_p) ≠ 0`. For an elliptic curve over `\bar F_p`, `E[p](\bar F_p)` is `Z/p` if `E` is
  ordinary and `0` if `E` is supersingular, so this is the standard definition (equivalently, the
  Hasse invariant, the coefficient of `x^(p-1)` in `(x (x-1) (x-lam))^((p-1)/2)`, is nonzero).
* The order of `P` is prime to `p`: `Nat.Coprime (addOrderOf P) p`. The phrase `any element of
  f⁻¹(±λⁿ)` is read as every element (the existential reading would be trivial: the point over `λ`
  has order 2). All of `p`, `λ`, `n` are universally quantified, as in the question.
* Mathlib's group law needs a decidable equality on the base field; we use the classical one (the
  group law does not depend on this choice).
* The two `example`s below check the model: the equation of `legendre lam`, and that `lam ≠ 0`,
  `lam ≠ 1` is exactly Mathlib's `IsElliptic` condition when `2 ≠ 0`. The proof file also checks the
  datum of the question that `f⁻¹(λ)` consists of 2-torsion points.
-/

namespace OMA.S_mo_484620

/-- Decidable equality on `\bar F_p`, used by Mathlib's group law on points (classical). -/
noncomputable instance instDecidableEqAlgClosure (p : ℕ) [Fact p.Prime] :
    DecidableEq (AlgebraicClosure (ZMod p)) :=
  Classical.decEq _

/-- The Legendre curve `y^2 = x (x - 1) (x - lam) = x^3 - (1 + lam) x^2 + lam x` as a
Weierstrass curve (`a₁ = a₃ = a₆ = 0`, `a₂ = -(1 + lam)`, `a₄ = lam`). -/
def legendre {K : Type*} [Field K] (lam : K) : WeierstrassCurve K where
  a₁ := 0
  a₂ := -(1 + lam)
  a₃ := 0
  a₄ := lam
  a₆ := 0

/-- An elliptic curve `E` over `\bar F_p` is ordinary when `E[p](\bar F_p) ≠ 0`, i.e. when it has a
nonzero point `P` with `p • P = 0` (necessarily a point of order exactly `p`). -/
def IsOrdinary (p : ℕ) [Fact p.Prime] (E : WeierstrassCurve (AlgebraicClosure (ZMod p))) : Prop :=
  ∃ P : E.toAffine.Point, P ≠ 0 ∧ p • P = 0

/-- Control: the Weierstrass equation of `legendre lam` is `y^2 = x (x - 1) (x - lam)`. -/
example {K : Type*} [Field K] (lam x y : K) :
    (legendre lam).toAffine.Equation x y ↔ y ^ 2 = x * (x - 1) * (x - lam) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [legendre]
  constructor <;> intro h <;> linear_combination h

/-- Control: if `2 ≠ 0`, `legendre lam` is an elliptic curve exactly when `lam ≠ 0` and `lam ≠ 1`. -/
example {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (lam : K) :
    (legendre lam).IsElliptic ↔ lam ≠ 0 ∧ lam ≠ 1 := by
  have hΔ : (legendre lam).Δ = 16 * lam ^ 2 * (lam - 1) ^ 2 := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, legendre]
    ring
  have h16 : (16 : K) ≠ 0 := by
    have : (16 : K) = 2 ^ 4 := by norm_num
    rw [this]
    exact pow_ne_zero 4 h2
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero, hΔ]
  simp [h16, sub_eq_zero]

theorem main :
    ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      ∀ lam : AlgebraicClosure (ZMod p), lam ≠ 0 → lam ≠ 1 →
        IsOrdinary p (legendre lam) →
          ∀ n : ℕ, ∀ P : (legendre lam).toAffine.Point,
            (P.xRep = ![lam ^ n, 1] ∨ P.xRep = ![-(lam ^ n), 1]) →
              Nat.Coprime (addOrderOf P) p := by
  sorry

end OMA.S_mo_484620
