import Mathlib

/-!
# Action-preserving isotopies of simple closed curves in ℝ⁴

Source: https://mathoverflow.net/questions/297150
Credit: Sudharsan Rajendiran

MathOverflow 297150: let `γ₁, γ₂` be simple closed curves in `ℝ⁴` and `λ = x₁ dy₁ + x₂ dy₂`, with
`∫_{γ₁} λ = ∫_{γ₂} λ`. The asker states (and asks for a reference for) the claim that there is an
isotopy `γ_t` from `γ₁` to `γ₂` through simple closed curves along which `∫_{γ_t} λ` is constant,
calling it intuitively obvious and being fairly confident of a proof. We state that claim.

Conventions: points of `ℝ⁴` are `v : Fin 4 → ℝ` with `x₁ = v 0`, `x₂ = v 1`, `y₁ = v 2`,
`y₂ = v 3`. A simple closed curve is a smooth (`C^∞`) `1`-periodic map `γ : ℝ → ℝ⁴`, injective on
`[0, 1)`, with nowhere vanishing velocity (a smooth embedded loop). Its action is
`∫₀¹ (x₁(s) y₁'(s) + x₂(s) y₂'(s)) ds`. An isotopy is a jointly smooth map `Γ : ℝ × ℝ → ℝ⁴`
with `Γ(0, ·) = γ₁`, `Γ(1, ·) = γ₂` and every `Γ(t, ·)`, `t ∈ [0, 1]`, a simple closed curve.
-/

namespace OMA.S_mo_297150

open Set

/-- `γ` is a smooth embedded `1`-periodic loop in `ℝ⁴`. -/
def IsLoop (γ : ℝ → Fin 4 → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) γ ∧ (∀ s, γ (s + 1) = γ s) ∧
    (∀ s ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1, γ s = γ t → s = t) ∧ (∀ s, deriv γ s ≠ 0)

/-- The action `∫_γ (x₁ dy₁ + x₂ dy₂)` over one period. -/
noncomputable def action (γ : ℝ → Fin 4 → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, (γ s 0 * deriv (fun u => γ u 2) s + γ s 1 * deriv (fun u => γ u 3) s)

theorem main : ∀ γ₁ γ₂ : ℝ → Fin 4 → ℝ, IsLoop γ₁ → IsLoop γ₂ → action γ₁ = action γ₂ →
    ∃ Γ : ℝ → ℝ → Fin 4 → ℝ, ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Γ p.1 p.2) ∧
      Γ 0 = γ₁ ∧ Γ 1 = γ₂ ∧ ∀ t ∈ Icc (0 : ℝ) 1, IsLoop (Γ t) ∧ action (Γ t) = action γ₁ := by
  sorry

end OMA.S_mo_297150
