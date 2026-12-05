import Mathlib

/-!
# Smooth extension of solutions to the Neumann problem

Source: https://mathoverflow.net/questions/412149 (node, 2021-12-20; CC BY-SA).
Credit: @Toolbloxindex

The question asks: "Does the Neumann-problem for the Laplace equation on a smooth bounded domain $\Omega \subset \mathbb{R}^{3}$ with smooth boundary data $g$ such that
\begin{equation}
\int_{\partial \Omega}g \, d \sigma = 0
\end{equation}
have a solution in $C^{\infty}(\overline{\Omega})$?" The solution must extend smoothly to an open neighborhood of the closure.

Conventions: The ambient space is `EuclideanSpace ℝ (Fin 3)` and the functions are real-valued.
A domain is a nonempty connected open set. Boundedness is `Bornology.IsBounded`, and smoothness
of the domain is given by local smooth negative sublevel sets with nonvanishing boundary gradients.
Boundary data are represented by ambient functions whose traces on `frontier Ω` locally agree
with smooth functions. Euclidean surface area is normalized two-dimensional Hausdorff measure
restricted to `frontier Ω`. The zero integral is a Mathlib set integral with integrability
explicit. The solution is represented by its extension, which is `ContDiffOn ℝ ∞` on an open
neighborhood of `closure Ω`. The equation uses Mathlib's Euclidean Laplacian on `Ω`. The
Neumann condition uses `fderiv` on `frontier Ω` in the direction of each local defining
function's outward gradient, with its positive norm moved to the data side of the equation.

Not stated here: The exterior-domain question and the request for references.
-/

namespace OMA.S_mo_412149

open MeasureTheory
open scoped ENNReal ContDiff

/-- The real three-dimensional Euclidean space of the problem. -/
abbrev Euclidean3 := EuclideanSpace ℝ (Fin 3)

/-- A smooth defining function near a boundary point, negative on the domain side. -/
def LocalDefiningFunction (Ω : Set Euclidean3) (x : Euclidean3)
    (U : Set Euclidean3) (ρ : Euclidean3 → ℝ) : Prop :=
  IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ ρ U ∧
    ρ x = 0 ∧ gradient ρ x ≠ 0 ∧
    Ω ∩ U = {y ∈ U | ρ y < 0}

/-- A bounded domain with a smooth local defining function at each boundary point. -/
def IsSmoothBoundedDomain (Ω : Set Euclidean3) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧
    (∀ x ∈ frontier Ω, ∃ U ρ, LocalDefiningFunction Ω x U ρ)

/-- Smoothness of the trace of ambient data on the boundary. -/
def SmoothBoundaryData (Ω : Set Euclidean3) (g : Euclidean3 → ℝ) : Prop :=
  ∀ x ∈ frontier Ω, ∃ (U : Set Euclidean3) (G : Euclidean3 → ℝ),
    IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ G U ∧ Set.EqOn g G (frontier Ω ∩ U)

/-- Normalized two-dimensional Hausdorff measure, restricted to the boundary in the integral. -/
noncomputable def surfaceMeasure : Measure Euclidean3 :=
  ENNReal.ofReal (Real.pi / 4) • Measure.hausdorffMeasure 2

theorem main :
    ∀ Ω : Set Euclidean3,
      (IsSmoothBoundedDomain Ω →
        ∀ g : Euclidean3 → ℝ,
          (SmoothBoundaryData Ω g ∧ IntegrableOn g (frontier Ω) surfaceMeasure ∧
              (∫ x in frontier Ω, g x ∂surfaceMeasure) = 0 →
            ∃ (u : Euclidean3 → ℝ) (V : Set Euclidean3),
              IsOpen V ∧ closure Ω ⊆ V ∧ ContDiffOn ℝ ∞ u V ∧
                (∀ x ∈ Ω, Laplacian.laplacian u x = 0) ∧
                (∀ x ∈ frontier Ω, ∀ U ρ,
                  (LocalDefiningFunction Ω x U ρ →
                    fderiv ℝ u x (gradient ρ x) = ‖gradient ρ x‖ * g x)))) := by sorry

end OMA.S_mo_412149
