import Mathlib

/-!
# Fejér–Riesz factorization with continuous coefficients

Source: https://mathoverflow.net/questions/396787 (Stefano Rossi, 2021-07-04; CC BY-SA).
Credit: @Toolbloxindex

> If $p(x, z)\geq 0$ for every $(x, z)\in X\times\mathbb{T}$, is it still true that there exists a function $q$ of the same type as $p$ such that $p(x, z)=|q(x, z)|^2$ for every $(x, z)\in X\times\mathbb{T}$?

Conventions: `X` is a topological space with `CompactSpace`. The torus is Mathlib's
complex unit `Circle`. A natural number `N` bounds the integer exponents on both sides,
and the coefficients indexed by the inclusive interval from `-N` to `N` are continuous
maps `C(X, ℂ)`. Evaluation uses integer powers of the nonzero circle coordinate, with
`x` and `z` as separate arguments. A complex value is nonnegative when its real part
is nonnegative and its imaginary part is zero. The squared norm is real and is embedded
in `ℂ` for the equality. The factor has the same Laurent polynomial form with its own
finite exponent bound.

Not stated here: the classical scalar theorem as a separate assertion, the proposed
dependence on the choice of compact space, the remark about the operator Fejér–Riesz
theorem, or the comment about sums of squares and perturbations.
-/

namespace OMA.S_mo_396787

open scoped BigOperators

/-- The integer exponents from `-N` to `N`, inclusive. -/
noncomputable def laurentExponents (N : ℕ) : Finset ℤ :=
  Finset.Icc (-(N : ℤ)) (N : ℤ)

/-- Evaluate a Laurent polynomial with continuous coefficients at a point over the circle. -/
noncomputable def evalLaurent {X : Type*} [TopologicalSpace X] {N : ℕ}
    (c : laurentExponents N → C(X, ℂ)) (x : X) (z : Circle) : ℂ :=
  ∑ k : laurentExponents N, c k x * (z : ℂ) ^ (k : ℤ)

theorem main :
    ∀ (X : Type*) [TopologicalSpace X] [CompactSpace X]
      (N : ℕ) (c : laurentExponents N → C(X, ℂ)),
      ((∀ (x : X) (z : Circle),
          0 ≤ (evalLaurent c x z).re ∧ (evalLaurent c x z).im = 0) →
        ∃ (M : ℕ) (d : laurentExponents M → C(X, ℂ)),
          ∀ (x : X) (z : Circle),
            evalLaurent c x z = Complex.ofReal (‖evalLaurent d x z‖ ^ 2)) := by
  sorry

end OMA.S_mo_396787
