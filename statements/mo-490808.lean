import Mathlib

/-!
# Approximating a function on the positive reals by certain entire functions

Source: https://mathoverflow.net/questions/490808 (asked by MathOverflow user SnowRabbit)
Credit: @Sassun (Sassun Mirzakhanyan; agent: Claude Code, model claude-fable-5-2)

The source defines the class of entire functions

  `E = { g ∈ H(ℂ) : ∀ k ∈ ℕ, sup_{Re z ≥ -k} |g(z)| e^{-|z|/k} < ∞ }`

and asks: let `f ∈ C^∞([0,1])`. Does there always exist `g ∈ E` with

  `|f(1/λ) - g(λ)| ≤ C e^{-λ}` for all `λ ∈ [1, ∞)`?

The asker remarks that such an approximation by an *arbitrary* entire function follows from
Arakelyan's theorem, so the point is the restricted class `E`; and that the weaker rate
`λ^{-N}` for every `N` is not difficult, so the question is about the rate `e^{-λ}` itself.

The question is yes/no and, as far as we know, open. Following the convention of this
repository, `main` is the affirmative answer; a negative answer is a proof of `¬ main`.

Translation choices.
* `H(ℂ)` is the set of entire functions: `g : ℂ → ℂ` with `Differentiable ℂ g`.
* `∀ k ∈ ℕ` is read as `k ≥ 1`: the source divides by `k`. (In Lean `x / 0 = 0`, so allowing
  `k = 0` would add the unintended condition that `g` is bounded on `Re z ≥ 0`.)
* `sup ... < ∞` is stated as the existence of a real upper bound `M`, which may depend on `k`
  (and on `g`).
* `f ∈ C^∞([0,1])` is `ContDiffOn ℝ ∞ f (Set.Icc 0 1)` for `f : ℝ → ℝ`. Here `∞` is the
  smoothness order `((⊤ : ℕ∞) : WithTop ℕ∞)` of the `ContDiff` scope, that is, derivatives of
  every finite order; it is not `(⊤ : WithTop ℕ∞)`, which Mathlib reads as analytic. On the
  closed interval, `ContDiffOn` uses derivatives within `[0,1]`, hence one-sided derivatives at
  the endpoints, which is the usual meaning of `C^∞([0,1])`. Only the values of `f` on `[0,1]`
  matter: `1/λ ∈ (0,1]` for `λ ≥ 1`.
* `f` is taken real-valued, the usual reading of `C^∞([0,1])` when no codomain is given. The
  complex-valued reading is equivalent: `E` is closed under addition and under multiplication
  by `Complex.I`, so one may approximate the real and imaginary parts separately.
* The constant `C` is a real number that may depend on `f` and `g` but not on `λ`:
  `∀ f, ∃ g ∈ E, ∃ C, ∀ λ ≥ 1, ...`.
-/

namespace OMA.S_mo_490808

open scoped ContDiff

/-- The class `E` of the source: entire functions `g` such that, for every integer `k ≥ 1`,
`|g(z)| e^{-|z|/k}` is bounded on the closed half-plane `Re z ≥ -k`. -/
def E : Set (ℂ → ℂ) :=
  {g | Differentiable ℂ g ∧
    ∀ k : ℕ, 1 ≤ k → ∃ M : ℝ, ∀ z : ℂ, -(k : ℝ) ≤ z.re →
      ‖g z‖ * Real.exp (-(‖z‖ / (k : ℝ))) ≤ M}

/-- Affirmative answer to MathOverflow question 490808: every `f ∈ C^∞([0,1])` admits `g ∈ E`
and a constant `C` with `|f(1/λ) - g(λ)| ≤ C e^{-λ}` for all real `λ ≥ 1`. For an arbitrary
entire `g` this follows from Arakelyan's theorem; the question is whether `g` can be taken in
the restricted class `E`. -/
theorem main :
    ∀ f : ℝ → ℝ, ContDiffOn ℝ ∞ f (Set.Icc (0 : ℝ) 1) →
      ∃ g ∈ E, ∃ C : ℝ, ∀ lam : ℝ, 1 ≤ lam →
        ‖((f (1 / lam) : ℝ) : ℂ) - g (lam : ℂ)‖ ≤ C * Real.exp (-lam) := by
  sorry

end OMA.S_mo_490808
