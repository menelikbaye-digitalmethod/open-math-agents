import Mathlib

/-!
# A conjecture about the barycenter of a polytope

Source: https://mathoverflow.net/questions/353415
Credit: @petepp2

For `n ≥ 2` let `Δ ⊆ ℝⁿ` be the polytope given by `0 ≤ xᵢ ≤ i(n+1-i) + 1` (`i = 1, …, n`) and
`fⱼ = 2xⱼ - xⱼ₊₁ - xⱼ₋₁ ≥ 0` (`j = 1, …, n`), with the convention `x₀ = xₙ₊₁ = 0`. Let
`ρ(x) = ∏_{1 ≤ i < j ≤ n+1} ((xᵢ - xᵢ₋₁) - (xⱼ - xⱼ₋₁))²` and let `x̄` be the barycenter of `Δ` with
respect to the density `ρ`. The conjecture (checked by the poser for `n = 2, 3, 4`) is
`x̄ᵢ > i(n+1-i)` for `i = 1, …, n`.

Coordinates are `x : Fin n → ℝ` with `xᵢ = x (i - 1)`; the barycenter inequality is stated after
clearing the (positive) denominator `∫_Δ ρ`: `i(n+1-i) ∫_Δ ρ < ∫_Δ xᵢ ρ`.
-/

namespace OMA.S_mo_353415

/-- `xₖ` for `0 ≤ k ≤ n + 1`, with `x₀ = xₙ₊₁ = 0`. -/
def ext {n : ℕ} (x : Fin n → ℝ) (k : ℕ) : ℝ :=
  if h : 1 ≤ k ∧ k ≤ n then x ⟨k - 1, by omega⟩ else 0

/-- The polytope `Δ`. -/
def Delta (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i : Fin n, 0 ≤ x i ∧ x i ≤ ((i : ℕ) + 1 : ℝ) * ((n : ℝ) - (i : ℕ)) + 1) ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ n → 0 ≤ 2 * ext x j - ext x (j + 1) - ext x (j - 1)}

/-- The density `ρ`. -/
def rho (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  ∏ q ∈ (Finset.Icc 1 (n + 1) ×ˢ Finset.Icc 1 (n + 1)).filter (fun q => q.1 < q.2),
    ((ext x q.1 - ext x (q.1 - 1)) - (ext x q.2 - ext x (q.2 - 1))) ^ 2

/-- MathOverflow 353415: the `ρ`-barycenter of `Δ` satisfies `x̄ᵢ > i(n+1-i)` for all `i`. -/
theorem main : ∀ n : ℕ, 2 ≤ n → ∀ i : Fin n,
    ((i : ℕ) + 1 : ℝ) * ((n : ℝ) - (i : ℕ)) * ∫ x in Delta n, rho n x <
      ∫ x in Delta n, x i * rho n x := by
  sorry

end OMA.S_mo_353415
