import Mathlib

/-!
# Approximating C¹ contact maps by smooth contact maps

Source: https://mathoverflow.net/questions/312270
Credit: Sudharsan Rajendiran

Let `α = dz - ∑ yᵢ dxᵢ` be the standard contact form on `ℝ^(2n+1)` with coordinates
`(x₁, …, xₙ, y₁, …, yₙ, z)`. A map `f : ℝ^k → ℝ^(2n+1)` is contact if `f^* α = 0`. Question 2 of the
post asks whether every `C¹` contact map `f : ℝ^k → ℝ^(2n+1)` (no restriction on `k`) can be
approximated, locally in the supremum norm, by `C^∞` contact maps. The asker writes that they expect
the answer to be negative; we state that expected answer: for some `n` and `k` there is a `C¹`
contact map that is not locally approximable.

Conventions: `ℝ^m` is `Fin m → ℝ`; a map to `ℝ^(2n+1)` is `(Fin n → ℝ) × (Fin n → ℝ) × ℝ`
(components `x`, `y`, `z`), with the sup norm. `C¹` is `ContDiff ℝ 1`, smooth is
`ContDiffOn ℝ (⊤ : ℕ∞)`. Locally approximable means: every point `p` has an open neighbourhood `U`
such that for every `ε > 0` some map, smooth and contact on `U`, is within `ε` of `f` at every point
of `U`.
-/

namespace OMA.S_mo_312270

/-- `f` satisfies `f^* α = 0` at `p` for `α = dz - ∑ yᵢ dxᵢ`: for every tangent vector `v`,
`dz(v) = ∑ yᵢ(p) dxᵢ(v)`. -/
def IsContactAt {n k : ℕ} (f : (Fin k → ℝ) → (Fin n → ℝ) × (Fin n → ℝ) × ℝ)
    (p : Fin k → ℝ) : Prop :=
  ∀ v : Fin k → ℝ, fderiv ℝ (fun q => (f q).2.2) p v =
    ∑ i, (f p).2.1 i * fderiv ℝ (fun q => (f q).1 i) p v

/-- `f` can be approximated locally in the supremum norm by `C^∞` contact maps. -/
def LocallyApproximable {n k : ℕ} (f : (Fin k → ℝ) → (Fin n → ℝ) × (Fin n → ℝ) × ℝ) : Prop :=
  ∀ p : Fin k → ℝ, ∃ U : Set (Fin k → ℝ), IsOpen U ∧ p ∈ U ∧
    ∀ ε : ℝ, 0 < ε → ∃ g : (Fin k → ℝ) → (Fin n → ℝ) × (Fin n → ℝ) × ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) g U ∧ (∀ q ∈ U, IsContactAt g q) ∧ ∀ q ∈ U, ‖f q - g q‖ < ε

/-- Expected negative answer to Question 2: some `C¹` contact map `ℝ^k → ℝ^(2n+1)` is not locally
approximable by `C^∞` contact maps. -/
theorem main : ∃ (n k : ℕ) (f : (Fin k → ℝ) → (Fin n → ℝ) × (Fin n → ℝ) × ℝ),
    ContDiff ℝ 1 f ∧ (∀ p, IsContactAt f p) ∧ ¬ LocallyApproximable f := by
  sorry

end OMA.S_mo_312270
