import Mathlib

/-!
# Linking number ±1 and the Hopf link

Source: https://mathoverflow.net/questions/202487
-- Credit: @max-otc

The question asks how to tell analytically whether two circles in `ℝ³` form a Hopf link. A comment
proposes using the linking number. Comments and an answer refute this: linking number `±1` does
not single out the Hopf link among links.

Claim stated (the refuted one): if two disjoint smooth embedded closed curves in `ℝ³` have
Gauss linking number `±1`, then the pair is ambient isotopic to the standard Hopf link.

Conventions:
* Curves are `2π`-periodic `C^∞` maps `ℝ → (Fin 3 → ℝ)`, injective on `[0, 2π)`, with nowhere
  vanishing derivative, and with disjoint images.
* The linking number is the Gauss integral
  `(1/4π) ∫∫ (γ₁(s) - γ₂(t)) · (γ₁'(s) × γ₂'(t)) / ‖γ₁(s) - γ₂(t)‖³ ds dt`,
  with the Euclidean norm written explicitly.
* The standard Hopf link is the unit circle in the `xy`-plane centred at the origin together with the
  unit circle in the `xz`-plane centred at `(1, 0, 0)`.
* Ambient isotopy: a family `H t` of homeomorphisms of `ℝ³`, jointly continuous (with its inverse)
  for `t ∈ [0, 1]`, with `H 0 = id`, such that `H 1` carries the two curves onto the two
  standard circles.
-/

namespace OMA.S_mo_202487

/-- Gauss linking integral of two closed curves parametrized over `[0, 2π]`. -/
noncomputable def lk (γ₁ γ₂ : ℝ → Fin 3 → ℝ) : ℝ :=
  (1 / (4 * Real.pi)) *
    ∫ s in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..(2 * Real.pi),
      ((γ₁ s - γ₂ t) ⬝ᵥ crossProduct (deriv γ₁ s) (deriv γ₂ t)) /
        (Real.sqrt (∑ i, (γ₁ s i - γ₂ t i) ^ 2)) ^ 3

/-- First standard circle: unit circle in the `xy`-plane centred at the origin. -/
def hopf₁ : Set (Fin 3 → ℝ) := {p | p 0 ^ 2 + p 1 ^ 2 = 1 ∧ p 2 = 0}

/-- Second standard circle: unit circle in the `xz`-plane centred at `(1, 0, 0)`. -/
def hopf₂ : Set (Fin 3 → ℝ) := {p | (p 0 - 1) ^ 2 + p 2 ^ 2 = 1 ∧ p 1 = 0}

theorem main :
    ∀ γ₁ γ₂ : ℝ → Fin 3 → ℝ,
      ContDiff ℝ ⊤ γ₁ → ContDiff ℝ ⊤ γ₂ →
      Function.Periodic γ₁ (2 * Real.pi) → Function.Periodic γ₂ (2 * Real.pi) →
      Set.InjOn γ₁ (Set.Ico 0 (2 * Real.pi)) → Set.InjOn γ₂ (Set.Ico 0 (2 * Real.pi)) →
      (∀ t, deriv γ₁ t ≠ 0) → (∀ t, deriv γ₂ t ≠ 0) →
      Disjoint (Set.range γ₁) (Set.range γ₂) →
      (lk γ₁ γ₂ = 1 ∨ lk γ₁ γ₂ = -1) →
      ∃ H : ℝ → (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ),
        H 0 = Homeomorph.refl _ ∧
        ContinuousOn (fun p : ℝ × (Fin 3 → ℝ) => H p.1 p.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) ∧
        ContinuousOn (fun p : ℝ × (Fin 3 → ℝ) => (H p.1).symm p.2)
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) ∧
        H 1 '' Set.range γ₁ = hopf₁ ∧ H 1 '' Set.range γ₂ = hopf₂ := by
  sorry

end OMA.S_mo_202487
