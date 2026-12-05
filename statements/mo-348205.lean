import Mathlib

/-!
# Multivariate Weierstrass preparation Theorem?

Source: https://mathoverflow.net/questions/348205
Credit: @lucataco

The question: let `(K, |.|)` be a complete local field with ring of integers `O`, let `C` be a
complete algebraic closure of `K`, let `m` be the open unit ball of `O_C` (the elements of `C`
of absolute value `< 1`) and let `K^s` be the separable closure of `K` in `C`. The asker recalls
that for one power series `f` in `O_K[[X]]` with `f'(0) ≠ 0`, every zero of `f` in `m` lies in
`K^s`, and asks: "Let `f(X_1,...,X_n)` in `O_K[[X_1,...,X_n]]^n` be such that
`det(∂_i f_j(0,...,0)) ≠ 0`. Let `(x_1,...,x_n)` in `m^n`. Does `f(x_1,...,x_n) = (0,...,0)`
imply `x_1,...,x_n` in `K^s`?"

Status on the page: no answer. In the comments Laurent Berger and reuns sketch an argument for
"yes" (approximate the zero by an algebraic point and apply a multivariate Hensel lemma, assuming
the zeros of `f` are isolated), and the asker accepts it.

What `main` states: the affirmative answer, for every `n`, with these encodings.
* A complete local field is a nontrivially normed field that is ultrametric, complete and
  locally compact (`ProperSpace`); these are exactly the nonarchimedean local fields.
* `C` is any normed field which is a normed `K`-algebra (so its norm extends the norm of `K`),
  complete, algebraically closed, and in which the elements algebraic over `K` are dense: this
  characterises the completion of an algebraic closure of `K`.
* An element of `O_K[[X_1,...,X_n]]` is a power series over `K` all of whose coefficients have
  norm at most `1`; its value at `x` is the sum (`tsum`) of `coefficient * monomial`, which
  converges for `x` in `m^n` because the terms tend to `0` in the complete ultrametric field `C`.
* `∂_i f_j(0)` is the coefficient of `X_i` in `f_j`; `x` in `m^n` means `‖x_i‖ < 1` for all `i`;
  `K^s` is `separableClosure K C`.
Not stated: the one-variable fact that the asker quotes as known, and the request for references.

The accompanying proof file refutes `main`: for `K = ℚ_2`, `C = ℂ_2`, `n = 2` and
`f_j = X_j (2 + X_1 + X_2)`, the Jacobian at `0` is twice the identity, but every point with
`x_1 + x_2 = -2` and `‖x_1‖ < 1` is a zero in `m^2`; taking `x_1` transcendental over `ℚ_2`
(such an `x_1` exists by a Baire category argument) gives a zero outside `K^s`.
-/

namespace OMA.S_mo_348205

open MvPowerSeries

/-- The value at `x` in `C^n` of a power series with coefficients in `K`: the sum over all
exponent vectors `m` of `coeff m f * x^m`. -/
noncomputable def evalAt {K C : Type} [NormedField K] [NormedField C] [NormedAlgebra K C] {n : ℕ}
    (f : MvPowerSeries (Fin n) K) (x : Fin n → C) : C :=
  ∑' m : Fin n →₀ ℕ, algebraMap K C (coeff m f) * m.prod (fun i e => x i ^ e)

/-- The Jacobian matrix at the origin: entry `(j, i)` is `∂ f_j / ∂ X_i (0)`, the coefficient
of `X_i` in `f_j`. -/
noncomputable def jacobianAtZero {K : Type} [Field K] {n : ℕ}
    (f : Fin n → MvPowerSeries (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun j i => coeff (Finsupp.single i 1) (f j)

theorem main :
    ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
      [ProperSpace K]
      (C : Type) [NormedField C] [NormedAlgebra K C] [CompleteSpace C] [IsAlgClosed C],
      Dense {z : C | IsAlgebraic K z} →
      ∀ (n : ℕ) (f : Fin n → MvPowerSeries (Fin n) K),
        (∀ j m, ‖coeff m (f j)‖ ≤ 1) →
        (jacobianAtZero f).det ≠ 0 →
        ∀ x : Fin n → C, (∀ i, ‖x i‖ < 1) → (∀ j, evalAt (f j) x = 0) →
          ∀ i, x i ∈ separableClosure K C := by
  sorry

end OMA.S_mo_348205
