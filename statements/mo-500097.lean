import Mathlib

/-!
# Generalized eigenfunctions of a parabolic monodromy operator

Source: https://mathoverflow.net/questions/500097/completeness-property-for-eigenfunctions-of-time-periodic-parabolic-pde

For a smooth uniformly elliptic scalar Dirichlet equation with a time-independent principal
part and a one-periodic drift, the monodromy sends the initial data to the solution at time
one. Its generalized eigenfunctions are conjectured to span a dense subspace of complex
`L²`. A bounded operator is specified by its action on smooth compactly supported initial
data, a dense class in `L²`.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_500097

open MeasureTheory

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable abbrev State {d : ℕ} (Ω : Set (Space d)) := Lp ℂ 2 (volume.restrict Ω)

/-- Local defining functions for a smooth boundary. -/
def HasSmoothBoundary {d : ℕ} (Ω : Set (Space d)) : Prop :=
  ∀ x ∈ frontier Ω, ∃ U : Set (Space d), IsOpen U ∧ x ∈ U ∧
    ∃ ρ : Space d → ℝ, ContDiffOn ℝ ⊤ ρ U ∧ fderiv ℝ ρ x ≠ 0 ∧
      ∀ y ∈ U, y ∈ Ω ↔ 0 < ρ y

/-- Spatial partial derivative of a complex-valued function. -/
noncomputable def spatialDeriv {d : ℕ} (i : Fin d) (φ : Space d → ℂ) (x : Space d) : ℂ :=
  fderiv ℝ φ x (EuclideanSpace.single i 1)

/-- Time-one Dirichlet solution operator, tested on smooth data supported in the interior. -/
def IsMonodromy {d : ℕ} (Ω : Set (Space d))
    (a : Space d → Matrix (Fin d) (Fin d) ℝ) (b : ℝ × Space d → Space d)
    (M : State Ω →L[ℂ] State Ω) : Prop :=
  ∀ (v : State Ω) (φ : Space d → ℂ), ContDiff ℝ ⊤ φ → HasCompactSupport φ →
    tsupport φ ⊆ Ω → (⇑v =ᵐ[volume.restrict Ω] φ) →
    ∃ u : ℝ × Space d → ℂ,
      ContinuousOn u (Set.Icc 0 1 ×ˢ closure Ω) ∧
      ContDiffOn ℝ ⊤ u (Set.Ioo 0 1 ×ˢ Ω) ∧
      (∀ x ∈ Ω, u (0, x) = φ x) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ frontier Ω, u (t, x) = 0) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ Ω,
        deriv (fun s => u (s, x)) t =
          (∑ i : Fin d, (b (t, x) i : ℂ) * spatialDeriv i (fun y => u (t, y)) x) +
            ∑ i : Fin d, ∑ j : Fin d,
              (a x i j : ℂ) * spatialDeriv i (spatialDeriv j (fun y => u (t, y))) x) ∧
      (⇑(M v) =ᵐ[volume.restrict Ω] fun x => u (1, x))

/-- The generalized eigenspaces have dense algebraic span. -/
theorem main :
    ∀ (d : ℕ), 0 < d → ∀ Ω : Set (Space d),
      IsOpen Ω → IsConnected Ω → Bornology.IsBounded Ω → HasSmoothBoundary Ω →
      ∀ (a : Space d → Matrix (Fin d) (Fin d) ℝ) (b : ℝ × Space d → Space d),
        (∀ i j, ContDiff ℝ ⊤ (fun x => a x i j)) → ContDiff ℝ ⊤ b →
        (∀ t x, b (t + 1, x) = b (t, x)) →
        (∃ c > (0 : ℝ), ∀ x ∈ Ω, ∀ ξ : Space d,
          c * ‖ξ‖ ^ 2 ≤ ∑ i : Fin d, ∑ j : Fin d, a x i j * ξ i * ξ j) →
        ∀ M : State Ω →L[ℂ] State Ω, IsMonodromy Ω a b M →
          Dense (↑(Submodule.span ℂ {v : State Ω | ∃ (eig : ℂ) (k : ℕ), 0 < k ∧
            ((M - eig • 1) ^ k) v = 0}) : Set (State Ω)) := by
  sorry

end OMA.S_mo_500097
