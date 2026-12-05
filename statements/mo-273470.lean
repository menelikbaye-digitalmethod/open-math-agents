import Mathlib

open Metric

namespace OMA.S_mo_273470

/-- A holomorphic disc in the open unit ball `B = {x | ‖x‖ < 1}` of the norm of `E`:
a map that is complex differentiable on the open unit disc `𝔻 = ball (0 : ℂ) 1`
and sends `𝔻` into `B`. -/
def IsHolDisc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (φ : ℂ → E) : Prop :=
  DifferentiableOn ℂ φ (ball (0 : ℂ) 1) ∧ ∀ z ∈ ball (0 : ℂ) 1, ‖φ z‖ < 1

/-- `φ` is a complex geodesic of the norm ball `B` joining `0` to `p`, in Lempert's sense of an
extremal disc for the pair `(0, p)`, normalised by `φ 0 = 0` and `φ s = p` with `0 ≤ s < 1`
real: no holomorphic disc `ψ : 𝔻 → B` with `ψ 0 = 0` reaches `p` at a point `t` closer to the
centre than `s`. (For convex domains such as norm balls, Lempert's theorem identifies these
extremal discs with the Kobayashi complex geodesics through `0` and `p`, after a rotation
of the disc.) -/
def IsComplexGeodesic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (p : E) (φ : ℂ → E) (s : ℝ) : Prop :=
  IsHolDisc φ ∧ 0 ≤ s ∧ s < 1 ∧ φ 0 = 0 ∧ φ (s : ℂ) = p ∧
    ∀ (ψ : ℂ → E) (t : ℂ), IsHolDisc ψ → ‖t‖ < 1 → ψ 0 = 0 → ψ t = p → s ≤ ‖t‖

/-- `u` is a complex extreme point of the closed unit ball: it lies in the closed unit ball and
no non-degenerate affine complex disc `ζ ↦ u + ζ • v` (`‖ζ‖ ≤ 1`, `v ≠ 0`) through `u` stays
inside the closed unit ball. -/
def IsComplexExtreme {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (u : E) : Prop :=
  ‖u‖ ≤ 1 ∧ ∀ v : E, (∀ ζ : ℂ, ‖ζ‖ ≤ 1 → ‖u + ζ • v‖ ≤ 1) → v = 0

/-- Parametrisation of the complex geodesics from `0` to `p` in the unit ball `B` of an arbitrary
norm on a finite-dimensional complex space (this covers `ℂ^n` with any norm, in particular the
Cartan domains of type I, i.e. operator-norm balls of matrices).

Yes, they can be parametrised: a disc `φ` is a complex geodesic from `0` to `p` (normalised so
that `φ s = p` with `s` real) if and only if `s = ‖p‖` and `φ z = z • ψ z` on the unit disc,
where `ψ` ranges over all holomorphic maps from the unit disc into the closed unit ball with
`ψ ‖p‖ = p / ‖p‖`. Moreover, when `p / ‖p‖` is not a complex extreme point, this family contains
two different geodesics (non-uniqueness). -/
theorem main :
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (p : E) (hp0 : p ≠ 0) (hp1 : ‖p‖ < 1),
    (∀ (φ : ℂ → E) (s : ℝ), IsComplexGeodesic p φ s ↔
      (s = ‖p‖ ∧ ∃ ψ : ℂ → E, DifferentiableOn ℂ ψ (ball (0 : ℂ) 1) ∧
        (∀ z ∈ ball (0 : ℂ) 1, ‖ψ z‖ ≤ 1) ∧ ψ (‖p‖ : ℂ) = (‖p‖ : ℂ)⁻¹ • p ∧
        ∀ z ∈ ball (0 : ℂ) 1, φ z = z • ψ z)) ∧
    (¬ IsComplexExtreme ((‖p‖ : ℂ)⁻¹ • p) →
      ∃ φ₁ φ₂ : ℂ → E, IsComplexGeodesic p φ₁ ‖p‖ ∧ IsComplexGeodesic p φ₂ ‖p‖ ∧
        ∃ z ∈ ball (0 : ℂ) 1, φ₁ z ≠ φ₂ z) := by
  sorry

end OMA.S_mo_273470
