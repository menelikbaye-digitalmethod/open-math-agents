import Mathlib

/-!
# Convolution of L^p(G) and L^2(G) into L^2(G) implies compactness of an amenable group

Source: https://mathoverflow.net/questions/496093
Credit: @Andyi955

Let `G` be a locally compact Hausdorff topological group equipped with a regular left Haar
measure `μ`, and assume that `G` is amenable. If for some `p > 1` the convolution `f * g`
of every `f ∈ L^p(G, μ)` and `g ∈ L^2(G, μ)` is well-defined almost everywhere and lies in
`L^2(G, μ)`, then `G` must be compact.

Conventions:
* Amenability of `(G, μ)` is formulated via Reiter's condition `(P_2)`: for every compact set
  `K ⊆ G` and every `ε > 0`, there is a nonnegative unit vector `ξ ∈ L^2(G, μ)` that is
  `ε`-invariant under left translation by every `y ∈ K`. By Reiter's theorem, this is equivalent
  to the existence of a left-invariant mean on `L^∞(G, μ)` and to the Følner condition.
* Functions are real-valued (the complex-valued inclusion `L^p(G, ℂ) * L^2(G, ℂ) ⊆ L^2(G, ℂ)`
  is equivalent by splitting into real and imaginary parts).
* `p : ENNReal` satisfies `1 < p`, covering all `1 < p ≤ ∞`.
-/

namespace OMA.S_mo_496093

open MeasureTheory

/-- Convolution of two real-valued functions on a group `G` with respect to a measure `μ`,
defined by `(f * g)(x) = ∫ y, f y * g (y⁻¹ * x) ∂μ`. -/
noncomputable def conv {G : Type*} [Group G] [MeasurableSpace G]
    (μ : Measure G) (f g : G → ℝ) (x : G) : ℝ :=
  ∫ y, f y * g (y⁻¹ * x) ∂μ

/-- Reiter's condition `(P_2)` characterizing amenability of a locally compact Hausdorff group `G`
with respect to a left Haar measure `μ`. -/
def IsAmenable (G : Type*) [Group G] [TopologicalSpace G] [MeasurableSpace G]
    (μ : Measure G) : Prop :=
  ∀ K : Set G, IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∃ ξ : G → ℝ, MemLp ξ 2 μ ∧
      (∀ᵐ x ∂μ, 0 ≤ ξ x) ∧
      eLpNorm ξ 2 μ = 1 ∧
      ∀ y ∈ K, eLpNorm (fun x => ξ (y⁻¹ * x) - ξ x) 2 μ < ENNReal.ofReal ε

/-- If `G` is a locally compact Hausdorff amenable group with regular left Haar measure `μ` and
`L^p(G, μ) * L^2(G, μ) ⊆ L^2(G, μ)` for some `p > 1`, then `G` is compact. -/
theorem main :
    ∀ (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
      (μ : Measure G) [μ.IsHaarMeasure],
      μ.Regular →
      IsAmenable G μ →
      ∀ (p : ENNReal), 1 < p →
        (∀ f g : G → ℝ, MemLp f p μ → MemLp g 2 μ →
          (∀ᵐ x ∂μ, Integrable (fun y => f y * g (y⁻¹ * x)) μ) ∧
          MemLp (conv μ f g) 2 μ) →
        CompactSpace G := by
  sorry

end OMA.S_mo_496093
