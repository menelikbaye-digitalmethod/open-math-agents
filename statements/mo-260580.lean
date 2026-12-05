import Mathlib

/-!
# Proof of Taylor's Schwartz kernel estimate of pseudodifferential operators

Source: https://mathoverflow.net/questions/260580 (ClemensB, 26 January 2017)
Credit: @sobrien032

"Taylor claims that the above facts imply that $q$ can be written as

$\displaystyle q(\xi) = q_0(\xi) + \int_{0}^\infty p_\tau(e^{-\tau}\xi)\,\text{d}\tau$

where $q_0(\xi) \in C^\infty_c$ and $e^{s\tau}p_\tau(\xi)$ is bounded in the Schwartz space
$\mathcal{S}(\mathbb{R}^n)$ for $0 \leq \tau < \infty$. Unfortunately, I do not see how this follows."

`main` states the decomposition from the above facts in the setting of the question.

* The frequency space is Euclidean `ℝ^n` with its Euclidean norm. We take `q` to be a
  complex-valued symbol independent of the spatial parameter, as in the reduction preceding
  the question. The order parameter `s` is real and satisfies `s < n` as in the stated setting.
* `IsSymbol` gives the usual order `-s`, type `(1, 0)` estimates for an `x`-independent
  symbol. For each derivative order the operator norm of the real Fréchet derivative gives
  equivalent bounds to the finitely many coordinate partial derivatives of that order.
* `AnnularBound` expresses the stated uniform bounds on all derivatives of the smooth
  functions `ξ ↦ r^s • q (r • ξ)` for `r ≥ 1` and `1 ≤ ‖ξ‖ ≤ 2`.
* `q₀` is smooth with compact support. Every `p τ` is a Mathlib Schwartz function. The
  family may be extended by zero to negative times, which do not enter the conditions.
  Uniform bounds for each Mathlib Schwartz seminorm mean boundedness in the Schwartz topology.
* The decomposition holds at every frequency, including zero. The integral is a complex
  Bochner integral in the real variable `τ` with Lebesgue measure, with integrability stated
  explicitly. The endpoint `0` has measure zero.
* The surrounding kernel estimate and Fourier-transform sketch supply context. The quoted
  intermediate implication is the step the asker requests help justifying.
-/

namespace OMA.S_mo_260580

open scoped ContDiff
open MeasureTheory

/-- The frequency space with its Euclidean norm. -/
abbrev Frequency (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The order `-s` symbol class of type `(1, 0)` for symbols independent of position. -/
def IsSymbol {n : ℕ} (s : ℝ) (q : Frequency n → ℂ) : Prop :=
  ContDiff ℝ ∞ q ∧
    ∀ m : ℕ, ∃ C : ℝ, ∀ ξ, ‖iteratedFDeriv ℝ m q ξ‖ ≤ C * (1 + ‖ξ‖) ^ (-s - (m : ℝ))

/-- All derivatives of the dilated symbols are uniformly bounded on the closed annulus. -/
def AnnularBound {n : ℕ} (s : ℝ) (q : Frequency n → ℂ) : Prop :=
  ∀ m : ℕ, ∃ C : ℝ, ∀ (r : ℝ), 1 ≤ r →
    ∀ ξ : Frequency n, 1 ≤ ‖ξ‖ → ‖ξ‖ ≤ 2 →
      ‖iteratedFDeriv ℝ m (fun η => r ^ s • q (r • η)) ξ‖ ≤ C

/-- The continuous scale decomposition of the symbol. -/
theorem main :
    ∀ (n : ℕ) (s : ℝ) (q : Frequency n → ℂ), s < (n : ℝ) →
      IsSymbol s q → AnnularBound s q →
      ∃ (q₀ : Frequency n → ℂ) (p : ℝ → SchwartzMap (Frequency n) ℂ),
        ContDiff ℝ ∞ q₀ ∧ HasCompactSupport q₀ ∧
        (∀ k m : ℕ, ∃ C : ℝ, ∀ τ : ℝ, 0 ≤ τ →
          SchwartzMap.seminorm ℝ k m (Real.exp (s * τ) • p τ) ≤ C) ∧
        ∀ ξ : Frequency n,
          IntegrableOn (fun τ : ℝ => p τ (Real.exp (-τ) • ξ)) (Set.Ioi 0) ∧
          q ξ = q₀ ξ + ∫ τ in Set.Ioi (0 : ℝ), p τ (Real.exp (-τ) • ξ) := by
  sorry

end OMA.S_mo_260580
