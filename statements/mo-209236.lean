import Mathlib

/-!
# The hexagonal unit-frequency cosine sum

Source: https://mathoverflow.net/questions/209236
Credit: @strickvl

The weakest well-defined interpretation of the minimum for an almost
periodic sum is its infimum. The proposed maximizer itself attains it.
Signed weights and phases in [0,π) give all possible phase choices.
-/

namespace OMA.S_mo_209236

noncomputable def wave {N : ℕ} (a θ φ : Fin N → ℝ) (x : ℝ × ℝ) : ℝ :=
  ∑ i, a i * Real.cos (Real.cos (θ i)*x.1 + Real.sin (θ i)*x.2 + φ i)

noncomputable def bottom {N : ℕ} (a θ φ : Fin N → ℝ) : ℝ :=
  sInf (Set.range (wave a θ φ))

noncomputable def hex (x : ℝ × ℝ) : ℝ :=
  (Real.cos x.1 + Real.cos (x.1/2+Real.sqrt 3*x.2/2) +
    Real.cos (-x.1/2+Real.sqrt 3*x.2/2))/Real.sqrt 3

theorem main : IsLeast (Set.range hex) (-(Real.sqrt 3)/2) ∧
    ∀ N : ℕ, 3 ≤ N → ∀ a θ φ : Fin N → ℝ,
    Function.Injective θ → (∀ i, θ i ∈ Set.Ico 0 Real.pi ∧ φ i ∈ Set.Ico 0 Real.pi) →
    (∑ i, a i^2) = 1 → bottom a θ φ ≤ -(Real.sqrt 3)/2 := by
  sorry

end OMA.S_mo_209236
