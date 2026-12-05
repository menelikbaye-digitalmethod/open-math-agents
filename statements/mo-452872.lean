import Mathlib

/-!
# Spatial smoothness for a nonlocal Kuramoto ODE

Source: https://mathoverflow.net/questions/452872
Credit: @matteson

The explicit C∞ preservation question is read affirmatively. The torus is
R^d / Z^d with its flat Euclidean distance and Haar volume. The interaction
is the exact indicator of the closed distance-ε ball, not a smooth kernel.
The sum of squared circle distances below encodes the flat torus distance.

The source's dimension-dependent normalization σ_d is left as an arbitrary
positive constant σ: changing this constant only rescales positive time and
does not change the smoothness-preservation question.

Solutions are curves in L¹, so smoothness means existence of a smooth spatial
representative, rather than smoothness of every null-set modification. A
continuous representative on the torus is smooth precisely when its periodic
lift to R^d is C∞. The equation is an L¹ ODE, with its derivative identified
almost everywhere by the displayed integral. This is the strong form of the
fixed-point solutions mentioned in the source: its bounded sine interaction
is globally Lipschitz on L¹. Only time regularity is required of a solution;
no spatial regularity is assumed after the initial time.
-/

namespace OMA.S_mo_452872

open MeasureTheory
open scoped ContDiff

abbrev Torus (d : ℕ) := Fin d → AddCircle (1 : ℝ)

noncomputable abbrev State (d : ℕ) := Lp ℝ 1 (volume : Measure (Torus d))

/-- Closed flat-metric ball; the coordinate circle distances use period one. -/
def interactionBall (d : ℕ) (ε : ℝ) (x : Torus d) : Set (Torus d) :=
  {y | ∑ i, (dist (y i) (x i)) ^ 2 ≤ ε ^ 2}

noncomputable def interaction (d : ℕ) (ε σ : ℝ) (u : State d) (x : Torus d) : ℝ :=
  (σ * ε ^ (d + 2))⁻¹ *
    ∫ y in interactionBall d ε x, Real.sin (u y - u x)

/-- L¹ interpretation of smoothness in the spatial variable. -/
def HasSmoothRepresentative (d : ℕ) (u : State d) : Prop :=
  ∃ v : C(Torus d, ℝ),
    ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin d) =>
      v (fun i => (z i : AddCircle (1 : ℝ)))) ∧
    ∀ᵐ x ∂(volume : Measure (Torus d)), v x = u x

/-- The displayed ODE on nonnegative time, with equality in L¹ in space. -/
def IsSolution (d : ℕ) (ε σ : ℝ) (u : ℝ → State d) : Prop :=
  ContinuousOn u (Set.Ici 0) ∧
  ∀ t ∈ Set.Ici (0 : ℝ), ∃ v : State d,
    HasDerivWithinAt u v (Set.Ici 0) t ∧
    ∀ᵐ x ∂(volume : Measure (Torus d)), v x = interaction d ε σ (u t) x

theorem main : ∀ (d : ℕ), 0 < d → ∀ (ε σ : ℝ), 0 < ε → 0 < σ →
    ∀ u : ℝ → State d, IsSolution d ε σ u → HasSmoothRepresentative d (u 0) →
      ∀ t ∈ Set.Ici (0 : ℝ), HasSmoothRepresentative d (u t) := by
  sorry

end OMA.S_mo_452872
