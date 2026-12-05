import Mathlib

/-!
# Best convergence rate for convolutions on `ℤ/pℤ`

Source: https://mathoverflow.net/questions/148816 (asked by Maciej Skorski)
Credit: formalized by @fabiengrilleau

Let `X₁, …, X_n` be i.i.d. random variables with values in `ℤ_p = ℤ/pℤ`, with
`d_TV(X₁, U) < δ`, where `U` is the uniform law. The question:

  How fast, in terms of `δ` and `n` does the sum `X₁ + … + X_n` tend towards to the uniform
  distribution? I am interested in the best possible estimates, depending only on `δ` and `n`.

No answer was posted when the page was read on 2026-11-30 UTC. In the comments JP McCarthy points
to R. Urban, Some remarks on the random walk on finite groups, Colloq. Math. 74 (1997), 287-298.
The asker replies that they had already solved the problem with Fourier analysis (for big values
of `n`). That solution was not posted.

This statement answers the question for `δ ≤ 1/2`, reading the best estimate as one that holds on
every `ℤ/pℤ`. The best such estimate is `d_TV(X₁ + ⋯ + X_n, U) ≤ (2δ)^n / 2`.
* For every `p`, every law `μ` on `ℤ/pℤ` and every `n ≥ 1`,
  `d_TV(μ^{*n}, U) ≤ (2 d_TV(μ, U))^n / 2`. So `d_TV(μ, U) < δ` gives
  `d_TV(μ^{*n}, U) < (2δ)^n / 2`. This is a classical argument for random walks on finite groups:
  `μ^{*n} - U = (μ - U)^{*n}`, and `ℓ¹` norms are submultiplicative under convolution.
* For every `0 ≤ δ ≤ 1/2`, the law `μ = (1/2 + δ, 1/2 - δ)` on `ℤ/2ℤ` has `d_TV(μ, U) = δ` and
  `d_TV(μ^{*n}, U) = (2δ)^n / 2` for every `n`. Applied to every `δ' < δ`, this shows that no
  smaller function of `δ` and `n` bounds `d_TV(X₁ + ⋯ + X_n, U)` under `d_TV(X₁, U) < δ`.
The sharpness example lives on `ℤ/2ℤ`. Sharpness on `ℤ/pℤ` for a fixed odd `p` is not addressed,
nor is the range `δ > 1/2`. The formalization is this submission's own.

Formalization. A law on `ZMod p` is a function `μ : ZMod p → ℝ` with nonnegative values and sum
`1`. The law of `X₁ + ⋯ + X_n` is `lawSum μ n`, the `n`-fold convolution power, with
`(f ∗ g)(x) = ∑_y f(y) g(x - y)` and `lawSum μ 0` the point mass at `0`. Here `unif p` is the
uniform law, and `tv f g = (∑_x |f x - g x|) / 2` is the total variation distance.
-/

namespace OMA.S_mo_148816

/-- The convolution `(f ∗ g)(x) = ∑_y f(y) g(x - y)` on `ZMod p`. -/
noncomputable def conv {p : ℕ} [NeZero p] (f g : ZMod p → ℝ) (x : ZMod p) : ℝ :=
  ∑ y, f y * g (x - y)

/-- The law of `X₁ + ⋯ + X_n` for i.i.d. `X_i` of law `μ`, the `n`-fold convolution power. -/
noncomputable def lawSum {p : ℕ} [NeZero p] (μ : ZMod p → ℝ) : ℕ → ZMod p → ℝ
  | 0 => Pi.single 0 1
  | n + 1 => conv (lawSum μ n) μ

/-- The uniform law on `ZMod p`. -/
noncomputable def unif (p : ℕ) : ZMod p → ℝ := fun _ => 1 / p

/-- The total variation distance `(∑_x |f x - g x|) / 2`. -/
noncomputable def tv {p : ℕ} [NeZero p] (f g : ZMod p → ℝ) : ℝ := (∑ x, |f x - g x|) / 2

theorem main :
    (∀ (p : ℕ) [NeZero p] (μ : ZMod p → ℝ), (∀ x, 0 ≤ μ x) → ∑ x, μ x = 1 → ∀ n, 1 ≤ n →
      tv (lawSum μ n) (unif p) ≤ (2 * tv μ (unif p)) ^ n / 2) ∧
    (∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 / 2 → ∃ μ : ZMod 2 → ℝ, (∀ x, 0 ≤ μ x) ∧ ∑ x, μ x = 1 ∧
      tv μ (unif 2) = δ ∧ ∀ n, tv (lawSum μ n) (unif 2) = (2 * δ) ^ n / 2) := by
  sorry

end OMA.S_mo_148816
