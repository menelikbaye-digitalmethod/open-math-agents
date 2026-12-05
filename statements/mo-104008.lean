import Mathlib

/-!
# Expected absolute difference of two independent Poisson random variables

Source: https://mathoverflow.net/questions/104008 (mathsguy1, 2012-08-05)
Credit: @CydeWeys

The question asks for a closed-form expression for `E[|X - Y|]`, where `X` and `Y` are
independent Poisson random variables:
  `∑_{x=0}^∞ p(x) ∑_{y=0}^∞ |x - y| p(y)`.

What is stated: both the exact general identity for arbitrary rates `lam, μ ≥ 0` and the
classic equal-rate closed form in terms of modified Bessel functions `I_0` and `I_1`:
1. For all `0 ≤ lam` and `0 ≤ μ`:
   `E[|X - Y|] = (lam - μ) (P(X > Y) - P(X < Y)) + (lam + μ) P(X = Y)`
   `+ lam P(Y = X + 1) + μ P(X = Y + 1)`.
2. For all `0 ≤ lam`:
   `E[|X - Y|] = 2 * lam * exp (-2 * lam) * (I_0 (2 * lam) + I_1 (2 * lam))`.

Formalisation choices:
* `poissonPMF α k` is the Poisson probability mass `exp (-α) * α ^ k / k!` at `k : ℕ`.
* `absDiffExpectation lam μ` is the iterated series `∑' x, ∑' y, |(x : ℝ) - y| * p(lam, x) * p(μ, y)`.
* `modifiedBesselI k z` is `∑' m, (z / 2) ^ (2 * m + k) / (m! * (m + k)!)`.
-/

namespace OMA.S_mo_104008

/-- The Poisson probability mass function with parameter `α` at `k : ℕ`. -/
noncomputable def poissonPMF (α : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-α) * α ^ k / (k.factorial : ℝ)

/-- The expected absolute difference `E[|X - Y|]` of independent `Poisson(lam)` and
`Poisson(μ)` random variables. -/
noncomputable def absDiffExpectation (lam μ : ℝ) : ℝ :=
  ∑' x : ℕ, ∑' y : ℕ, |(x : ℝ) - (y : ℝ)| * poissonPMF lam x * poissonPMF μ y

/-- The modified Bessel function of the first kind of integer order `k : ℕ`. -/
noncomputable def modifiedBesselI (k : ℕ) (z : ℝ) : ℝ :=
  ∑' m : ℕ, (z / 2) ^ (2 * m + k) / ((m.factorial : ℝ) * ((m + k).factorial : ℝ))

/-- Closed-form identities for `E[|X - Y|]` of independent Poisson random variables, in the
general asymmetric case and the equal-rate Bessel case. -/
theorem main :
    (∀ lam μ : ℝ, 0 ≤ lam → 0 ≤ μ →
      absDiffExpectation lam μ =
        (lam - μ) * (∑' x : ℕ, ∑' y : ℕ,
          (if y < x then (1 : ℝ) else if x < y then -1 else 0) *
            poissonPMF lam x * poissonPMF μ y) +
        (lam + μ) * (∑' n : ℕ, poissonPMF lam n * poissonPMF μ n) +
        lam * (∑' n : ℕ, poissonPMF lam n * poissonPMF μ (n + 1)) +
        μ * (∑' n : ℕ, poissonPMF lam (n + 1) * poissonPMF μ n)) ∧
    (∀ lam : ℝ, 0 ≤ lam →
      absDiffExpectation lam lam =
        2 * lam * Real.exp (-2 * lam) *
          (modifiedBesselI 0 (2 * lam) + modifiedBesselI 1 (2 * lam))) := by
  sorry

end OMA.S_mo_104008
