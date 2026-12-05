import Mathlib

/-!
# Optimal Gaussian envelopes for finite Gaussian mixtures

Source: https://mathoverflow.net/questions/134080
Credit: @strickvl

The printed exponential has a positive sign and the height a is to be
minimized. The motivating rejection sampler instead needs a normalized
Gaussian proposal q times a constant M. These give two different extrema.
All scales are standard deviations. Signed weights are allowed when the
resulting mixture is nonnegative everywhere.
-/

namespace OMA.S_mo_134080

noncomputable def pdf (b s x : ℝ) : ℝ :=
  Real.exp (-((x-b)^2)/(2*s^2)) / (s*Real.sqrt (2*Real.pi))

noncomputable def mix {n : ℕ} (w μ σ : Fin n → ℝ) (x : ℝ) : ℝ :=
  ∑ i, w i * pdf (μ i) (σ i) x

noncomputable def printedHeights (f : ℝ → ℝ) : Set ℝ :=
  {a | ∃ b c : ℝ, 0 < c ∧ ∀ x, f x ≤ a * Real.exp ((x-b)^2/(2*c^2))}

noncomputable def proposals (f : ℝ → ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | 0 < p.2.2 ∧ ∀ x, f x ≤ p.1 * pdf p.2.1 p.2.2 x}

theorem main : ∀ n : ℕ, 0 < n → ∀ w μ σ : Fin n → ℝ,
    (∑ i, w i) = 1 → (∀ i, 0 < σ i) → (∀ x, 0 ≤ mix w μ σ x) →
    sInf (printedHeights (mix w μ σ)) = 0 ∧
    0 ∉ printedHeights (mix w μ σ) ∧
    ∃! p : ℝ × ℝ × ℝ, p ∈ proposals (mix w μ σ) ∧
      ∀ q ∈ proposals (mix w μ σ), p.1 ≤ q.1 := by
  sorry

end OMA.S_mo_134080
