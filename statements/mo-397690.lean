import Mathlib

/-!
# Quasi-smoothness of `X₃₈ = {f_λ = 0} ⊂ ℙ(5,6,8,19)` for some `λ ≠ 0`

Source: https://mathoverflow.net/questions/397690

Question (MathOverflow 397690, 2021). In the weighted projective space `ℙ(5,6,8,19)`, with weighted
homogeneous coordinates `x, y, z, w` of weights `5, 6, 8, 19` (in this order), the asker wants an
explicit quasi-smooth weighted K3 hypersurface `X₃₈` (degree `38 = 5 + 6 + 8 + 19`). The candidate is
`f(x,y,z,w) = z x^6 - z y^5 + y z^4 + w^2 + λ x^4 y^3`, where `λ ∈ ℂ^*` is a nonzero constant that
is still to be chosen. The question is how to prove that, for some `λ ∈ ℂ^*`, the weighted
projective hypersurface defined by `f` is quasi-smooth.

`main` is that claim: there is a nonzero complex number `c` (the `λ` of the question) such that
`f_c` is weighted homogeneous of weighted degree `38` (so that it defines a hypersurface
`X₃₈ ⊂ ℙ(5,6,8,19)`) and this hypersurface is quasi-smooth. The claim is existential, exactly as
asked: `c` is not fixed in advance.

Conventions.
* The coordinates `x, y, z, w` are the variables `X 0, X 1, X 2, X 3` of
  `MvPolynomial (Fin 4) ℂ`, with weights `5, 6, 8, 19` (`coordWeights`); the base field is `ℂ`.
* Mathlib has no weighted projective space. Following the standard definition (Iano-Fletcher,
  Working with weighted complete intersections), a hypersurface `X = {F = 0} ⊂ ℙ(w)` defined by
  a weighted homogeneous polynomial `F` is quasi-smooth if its affine cone `{F = 0} ⊂ ℂ⁴` is
  smooth outside the origin. By the Jacobian criterion this means: at every point `p ≠ 0` with
  `F(p) = 0` some partial derivative `∂F/∂xᵢ` does not vanish at `p` (`QuasiSmooth`). By Euler's
  relation `Σ wᵢ xᵢ ∂F/∂xᵢ = deg F · F`, a common zero of all partial derivatives is automatically a
  zero of `F`, so this says that the origin is the only common zero of the partial derivatives.
* Weighted homogeneous of degree `38` is Mathlib's `MvPolynomial.IsWeightedHomogeneous` for the
  weights `coordWeights`: the coefficient of a monomial `x^a y^b z^c w^d` can be nonzero only if
  `5a + 6b + 8c + 19d = 38`.
* The remarks of the question and its two edits, which ask whether a proof strategy (Bertini
  applied to the homogenised pencil in `ℙ⁴`) works, concern the method and are not formalized.
-/

namespace OMA.S_mo_397690

open MvPolynomial

/-- The weights `5, 6, 8, 19` of the coordinates `x, y, z, w` of `ℙ(5,6,8,19)`, where `x` is the
variable `X 0`, `y` is `X 1`, `z` is `X 2` and `w` is `X 3`. -/
def coordWeights : Fin 4 → ℕ := ![5, 6, 8, 19]

/-- The polynomial `f(x,y,z,w) = z x^6 - z y^5 + y z^4 + w^2 + c x^4 y^3` of the question, with
`x = X 0`, `y = X 1`, `z = X 2`, `w = X 3`. The parameter `c` is the `λ` of the question. -/
noncomputable def f (c : ℂ) : MvPolynomial (Fin 4) ℂ :=
  X 2 * X 0 ^ 6 - X 2 * X 1 ^ 5 + X 1 * X 2 ^ 4 + X 3 ^ 2 + C c * X 0 ^ 4 * X 1 ^ 3

/-- A polynomial `F` in `n` variables over `ℂ` is *quasi-smooth* if the affine cone `{F = 0} ⊂ ℂⁿ`
is smooth outside the origin; by the Jacobian criterion: for every point `p ≠ 0` with `F(p) = 0`
some partial derivative `∂F/∂xᵢ` is nonzero at `p`. For a weighted homogeneous `F` this is the
definition of the hypersurface `{F = 0}` of a weighted projective space being quasi-smooth. -/
def QuasiSmooth {n : ℕ} (F : MvPolynomial (Fin n) ℂ) : Prop :=
  ∀ p : Fin n → ℂ, p ≠ 0 → eval p F = 0 → ∃ i, eval p (pderiv i F) ≠ 0

/-- For some nonzero `c`, the polynomial `f_c` is weighted homogeneous of degree `38` for the
weights `(5, 6, 8, 19)` and the hypersurface `{f_c = 0} ⊂ ℙ(5,6,8,19)` is quasi-smooth. -/
theorem main :
    ∃ c : ℂ, c ≠ 0 ∧ IsWeightedHomogeneous coordWeights (f c) 38 ∧ QuasiSmooth (f c) := by
  sorry

end OMA.S_mo_397690
