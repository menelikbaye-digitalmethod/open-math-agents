import Mathlib

/-!
# Second Robin variational level on planar exteriors

Sources:
* https://arxiv.org/abs/2610.34320
* https://arxiv.org/html/2307.14286, Conjecture 1.2.

The original conjecture compares the exterior of a bounded simply connected
smooth domain with the exterior of a disk of equal area or equal perimeter.
The 2026 paper establishes the fixed-area case for convex domains. The
variational level also covers the case where the second eigenvalue has
not split off from the essential spectrum.

We compute the min-max level on restrictions of compactly supported smooth
functions, a form core for the exterior Robin problem on a smooth domain.
-/

namespace OMA.S_arxiv_2610_34320

open MeasureTheory
open scoped ContDiff

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def SmoothDomain (Ω : Set Plane) : Prop :=
  IsOpen Ω ∧ Ω.Nonempty ∧ Bornology.IsBounded Ω ∧ SimplyConnectedSpace Ω ∧
    ∀ x ∈ frontier Ω,
      ∃ (e : Plane ≃ᵃⁱ[ℝ] Plane) (r : ℝ) (g : ℝ → ℝ),
        0 < r ∧ ContDiff ℝ ∞ g ∧
          ∀ y ∈ Metric.ball x r, y ∈ Ω ↔ g ((e y) 0) < (e y) 1

def exterior (Ω : Set Plane) : Set Plane := (closure Ω)ᶜ

noncomputable def perimeter (Ω : Set Plane) : ℝ :=
  (μH[1] (frontier Ω)).toReal

noncomputable def robinQuotient (α : ℝ) (Ω : Set Plane) (u : Plane → ℝ) : ℝ :=
  ((∫ x in exterior Ω, ‖fderiv ℝ u x‖ ^ 2) +
    α * (∫ x in frontier Ω, (u x) ^ 2 ∂μH[1])) /
    (∫ x in exterior Ω, (u x) ^ 2)

noncomputable def secondLevel (α : ℝ) (Ω : Set Plane) : ℝ :=
  sInf {a | ∃ W : Submodule ℝ (Plane → ℝ),
    Module.Finite ℝ W ∧ Module.finrank ℝ W = 2 ∧
    (∀ u ∈ W, ContDiff ℝ ∞ u ∧ HasCompactSupport u) ∧
    Function.Injective (fun u : W => (exterior Ω).domRestrict u.val) ∧
    a = sSup {b | ∃ u : W, u ≠ 0 ∧ b = robinQuotient α Ω u.val}}

theorem main : ∀ Ω : Set Plane, SmoothDomain Ω → ∀ α R : ℝ, 0 < R →
    let disk := Metric.ball (0 : Plane) R
    (volume Ω = volume disk → secondLevel α Ω ≤ secondLevel α disk) ∧
      (perimeter Ω = perimeter disk → secondLevel α Ω ≤ secondLevel α disk) := by
  sorry

end OMA.S_arxiv_2610_34320
