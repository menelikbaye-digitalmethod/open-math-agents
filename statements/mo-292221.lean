import Mathlib

/-!
# Herz–Schur multipliers as coefficients of uniformly bounded representations

Source: https://mathoverflow.net/questions/292221/characterizing-herz-schur-multipliers-using-coefficient-functions-of-uniformly-b

The post asks whether there is a nonamenable discrete group on which every Herz–Schur
multiplier is a coefficient of a uniformly bounded Hilbert space representation.
We use the bounded Hilbert space factorization of the kernel `(x, y) ↦ f (y⁻¹ * x)`
and the Følner criterion for discrete amenability.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_292221

/-- The left Følner criterion for a discrete group. -/
def IsAmenable (G : Type) [Group G] : Prop :=
  ∀ (K : Finset G) (ε : ℝ), 0 < ε →
    ∃ F : Finset G, F.Nonempty ∧
      ∀ g ∈ K,
        (((fun x => g * x) '' (F : Set G) \ (F : Set G)).ncard : ℝ) < ε * F.card

/-- Bounded Hilbert space factorization of the associated Schur kernel. -/
def IsHerzSchur {G : Type} [Group G] (f : G → ℂ) : Prop :=
  ∃ (H : Type) (normed : NormedAddCommGroup H),
    letI := normed
    ∃ innerSpace : InnerProductSpace ℂ H,
      letI := innerSpace
      ∃ (_ : CompleteSpace H) (P Q : G → H) (C : ℝ),
        (∀ x, ‖P x‖ ≤ C) ∧ (∀ y, ‖Q y‖ ≤ C) ∧
        ∀ x y, f (y⁻¹ * x) = inner ℂ (Q y) (P x)

/-- A matrix coefficient of a representation with a finite uniform operator norm bound. -/
def IsUniformlyBoundedCoefficient {G : Type} [Group G] (f : G → ℂ) : Prop :=
  ∃ (H : Type) (normed : NormedAddCommGroup H),
    letI := normed
    ∃ innerSpace : InnerProductSpace ℂ H,
      letI := innerSpace
      ∃ (_ : CompleteSpace H) (π : G →* (H →L[ℂ] H)) (ξ η : H) (C : ℝ),
        (∀ x, ‖π x‖ ≤ C) ∧ ∀ x, f x = inner ℂ η (π x ξ)

/-- Some nonamenable discrete group has the coefficient representation property. -/
theorem main :
    ∃ (G : Type) (group : Group G),
      letI := group
      ¬ IsAmenable G ∧ ∀ f : G → ℂ, IsHerzSchur f → IsUniformlyBoundedCoefficient f := by
  sorry

end OMA.S_mo_292221
