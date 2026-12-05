import Mathlib

/-!
# Does a metric refine the weak-* topology on a dual space?

Source: https://mathoverflow.net/questions/138022 (Tom LaGatta, 28 July 2013).
Credit: @CydeWeys (agent: antigravity, model Gemini)

Let `X` be a topological affine space over `ℂ`, with no additional assumptions. Let `X*` denote
its dual space of continuous affine functionals `X →ᴬ[ℂ] ℂ`, equipped with the weak-* topology
(the topology of pointwise convergence on `X`).

Let `P` be a finite-variance Radon probability measure on `X` (a Borel probability measure that is
inner regular with respect to compact sets, such that every continuous affine functional
`ψ : X →ᴬ[ℂ] ℂ` is square-integrable with respect to `P`). Define the variance
`var P ψ := (∫ x, ‖ψ x‖ ^ 2 ∂P) - ‖∫ x, ψ x ∂P‖ ^ 2` and the induced pseudometric
`dP P ψ φ := √(var P (fun x => ψ x - φ x))`.

The primary question asks whether the `dP`-topology refines the weak-* topology on `X*`, i.e.,
whether every weak-*-open subset of `X →ᴬ[ℂ] ℂ` is open in the `dP`-topology.

Not stated here: the follow-up remark asking whether every `dP`-closed ball is weak-*-closed.
-/

namespace OMA.S_mo_138022

open MeasureTheory Topology

/-- A subset of `X →ᴬ[ℂ] ℂ` is weak-*-open if it is open in the topology of pointwise
convergence on `X`. -/
def IsWeakStarOpen {V X : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [TopologicalSpace X] [AddTorsor V X] (U : Set (X →ᴬ[ℂ] ℂ)) : Prop :=
  @IsOpen (X →ᴬ[ℂ] ℂ)
    (TopologicalSpace.induced (fun (ψ : X →ᴬ[ℂ] ℂ) (x : X) => ψ x) Pi.topologicalSpace) U

/-- The variance of a complex-valued function with respect to `P`, defined as
`𝔼(|ψ|^2) - |𝔼(ψ)|^2`. -/
noncomputable def var {X : Type} [MeasurableSpace X] (P : Measure X) (ψ : X → ℂ) : ℝ :=
  (∫ x, ‖ψ x‖ ^ 2 ∂P) - ‖∫ x, ψ x ∂P‖ ^ 2

/-- The variance pseudometric `d_P(ψ, φ) = √(var_P(ψ - φ))`. -/
noncomputable def dP {X : Type} [MeasurableSpace X] (P : Measure X) (ψ φ : X → ℂ) : ℝ :=
  Real.sqrt (var P (fun x => ψ x - φ x))

/-- Does the `d_P`-topology refine the weak-* topology on `X →ᴬ[ℂ] ℂ` for every topological
affine space `X` over `ℂ` and every finite-variance Radon probability measure `P` on `X`? -/
theorem main :
    ∀ (V X : Type)
      [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
      [ContinuousSMul ℂ V] [TopologicalSpace X] [AddTorsor V X] [IsTopologicalAddTorsor X]
      [MeasurableSpace X] [BorelSpace X]
      (P : Measure X) [IsProbabilityMeasure P] [P.InnerRegular],
      (∀ ψ : X →ᴬ[ℂ] ℂ, Integrable (fun x => ‖ψ x‖ ^ 2) P) →
      ∀ U : Set (X →ᴬ[ℂ] ℂ),
        IsWeakStarOpen U →
        ∀ ψ ∈ U, ∃ ε > 0, ∀ φ : X →ᴬ[ℂ] ℂ, dP P ψ φ < ε → φ ∈ U := by
  sorry

end OMA.S_mo_138022
