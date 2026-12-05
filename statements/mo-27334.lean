import Mathlib

/-!
# Existence of weak limits (MathOverflow 27334)

Source: https://mathoverflow.net/questions/27334
-- Credit: @max-otc

Question (Harun Šiljak): does existence of the right-hand side imply existence of the
left-hand side in
  w.lim_{λ→λ₀} f_λ(t) = w.lim_{Δt→0} (1/(2Δt)) (w.lim_{λ→λ₀} ∫_{t-Δt}^{t+Δt} f_λ(τ) dτ),
where w.lim is the limit in the space of distributions (weak limit against test functions)?
The question asks for general distributions, and, if that fails, for locally integrable
functions. The comments say the integral only makes sense for locally integrable `f_λ`.

Reading (the locally integrable case): `f l : ℝ → ℝ` is locally integrable for every `l`.
Test functions are smooth, compactly supported `φ : ℝ → ℝ`. The weak limit as `λ → λ₀` is taken
along `𝓝[≠] λ₀`, and exists if for every test function `φ` the pairing converges. The inner
function of `t` is `(1/(2h)) ∫_{t-h}^{t+h} f_λ(τ) dτ`, paired with `φ`. The right-hand side
exists if, for all small `h > 0`, the inner limit exists for every test function, giving a
functional `U h`, and then `U h φ` converges as `h → 0⁺` for every test function `φ`.
The claim is that the left-hand side then exists: `∫ f_λ φ` converges as `λ → λ₀`
for every test function `φ`.
-/

open Filter Topology MeasureTheory
open scoped ContDiff

namespace OMA.S_mo_27334

/-- A test function: smooth with compact support. -/
def IsTest (φ : ℝ → ℝ) : Prop := ContDiff ℝ ∞ φ ∧ HasCompactSupport φ

theorem main :
    ∀ (f : ℝ → ℝ → ℝ) (lam0 : ℝ),
      (∀ l : ℝ, LocallyIntegrable (f l)) →
      (∃ U : ℝ → (ℝ → ℝ) → ℝ,
        (∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ φ : ℝ → ℝ, IsTest φ →
          Tendsto
            (fun l : ℝ => ∫ t : ℝ, φ t * ((1 / (2 * h)) * ∫ τ in (t - h)..(t + h), f l τ))
            (𝓝[≠] lam0) (𝓝 (U h φ))) ∧
        (∀ φ : ℝ → ℝ, IsTest φ →
          ∃ M : ℝ, Tendsto (fun h : ℝ => U h φ) (𝓝[>] (0 : ℝ)) (𝓝 M))) →
      ∀ φ : ℝ → ℝ, IsTest φ →
        ∃ L : ℝ, Tendsto (fun l : ℝ => ∫ t : ℝ, f l t * φ t) (𝓝[≠] lam0) (𝓝 L) := by
  sorry

end OMA.S_mo_27334
