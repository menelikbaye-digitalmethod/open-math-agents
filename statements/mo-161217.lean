import Mathlib

/-!
# Is there an example where the error of Gauss-Laguerre quadrature does not vanish?

Source: https://mathoverflow.net/questions/161217 (gondolier, 24 March 2014).

The `n`-th Gauss-Laguerre quadrature rule approximates `∫_{0}^{∞} f(x) e^{-x} dx` by
`Q_n(f) = ∑_{i=1}^n f(x_i) w_i`, where `x_1, …, x_n` are the roots of the `n`-th Laguerre
polynomial `L_n(x) = ∑_{k=0}^n (-1)^k C(n, k) x^k / k!` and `w_i = 1 / (x_i (L_n'(x_i))^2)`.

The question asks whether there exists a smooth function `f` on `(0, ∞)` such that the
approximation error `E_n(f) = ∫_{0}^{∞} f(x) e^{-x} dx - Q_n(f)` does not converge to `0`
as `n → ∞`.

This file states the affirmative answer (for a globally `C^∞` nonnegative exponentially
integrable function `f : ℝ → ℝ`), together with the well-definedness of the `n` distinct
positive simple roots of `L_n` for all `n ≥ 1`.
-/

namespace OMA.S_mo_161217

/-- The `n`-th Laguerre polynomial `L_n(x) = ∑_{k=0}^n (-1)^k C(n, k) x^k / k!`. -/
noncomputable def laguerrePoly (n : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C ((-1 : ℝ) ^ k * (Nat.choose n k : ℝ) / (k.factorial : ℝ)) * Polynomial.X ^ k

/-- The `n`-point Gauss-Laguerre quadrature sum `∑_{x ∈ roots(L_n)} f(x) / (x * (L_n'(x))^2)`. -/
noncomputable def gaussLaguerreQuad (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ x ∈ (laguerrePoly n).roots.toFinset,
    f x / (x * ((laguerrePoly n).derivative.eval x) ^ 2)

/-- The `n`-th Gauss-Laguerre quadrature error `∫_{x > 0} f(x) e^{-x} dx - Q_n(f)`. -/
noncomputable def gaussLaguerreError (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  (∫ x in Set.Ioi (0 : ℝ), f x * Real.exp (-x)) - gaussLaguerreQuad n f

/-- For every `n ≥ 1`, `L_n` has `n` distinct strictly positive simple real roots, and there
exists a globally smooth (`C^∞`), nonnegative function `f : ℝ → ℝ` with
`∫_{x > 0} f(x) e^{-x} dx < ∞` whose Gauss-Laguerre quadrature error does not tend to `0`. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n →
      (laguerrePoly n).roots.toFinset.card = n ∧
      ∀ x ∈ (laguerrePoly n).roots.toFinset,
        0 < x ∧ (laguerrePoly n).derivative.eval x ≠ 0) ∧
    ∃ f : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) f ∧
      (∀ x : ℝ, 0 ≤ f x) ∧
      MeasureTheory.IntegrableOn (fun x => f x * Real.exp (-x)) (Set.Ioi 0) MeasureTheory.volume ∧
      ¬ Filter.Tendsto (fun n => gaussLaguerreError n f) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mo_161217
