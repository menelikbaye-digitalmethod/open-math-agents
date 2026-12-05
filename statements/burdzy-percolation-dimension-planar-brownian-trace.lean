import Mathlib
import Mathlib.Probability.BrownianMotion.Basic

/-!
# Percolation dimension of the planar Brownian trace

Krzysztof Burdzy, "My favorite open problems", Problem 3.
https://sites.math.washington.edu/~burdzy/open_mathjax.php
Credit: @huddster2000

The percolation dimension of a set `B` is the infimum of the Hausdorff dimensions
of the Jordan arcs `A ⊆ B` containing at least two distinct points. A Jordan arc
is a set homeomorphic to a line segment; such sets are exactly the ranges of
continuous injections of the compact unit interval (a continuous injection from a
compact space into a Hausdorff space is a homeomorphism onto its image, and its
range has at least two points). The question asks whether the percolation
dimension of the trace `X[0,1]` of planar Brownian motion equals `1`, almost
surely. Planar Brownian motion has two independent standard real Brownian
coordinates. Hausdorff dimension on `ℝ × ℝ` (sup metric) agrees with the
Euclidean one, since the two metrics are bi-Lipschitz equivalent.
-/

namespace OMA.S_burdzy_percolation_dimension_planar_brownian_trace

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

abbrev Plane := ℝ × ℝ

def Trace {Ω : Type} (X Y : ℝ≥0 → Ω → ℝ) (ω : Ω) : Set Plane :=
  (fun t => (X t ω, Y t ω)) '' Set.Icc 0 1

def IsJordanArcIn (B : Set Plane) (γ : Set.Icc (0 : ℝ) 1 → Plane) : Prop :=
  Continuous γ ∧ Function.Injective γ ∧ Set.range γ ⊆ B

noncomputable def percolationDim (B : Set Plane) : ℝ≥0∞ :=
  ⨅ (γ : Set.Icc (0 : ℝ) 1 → Plane) (_ : IsJordanArcIn B γ), dimH (Set.range γ)

theorem main : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ≥0 → Ω → ℝ), IsBrownianReal X P → IsBrownianReal Y P →
    IndepFun (fun ω t => X t ω) (fun ω t => Y t ω) P →
    ∀ᵐ ω ∂P, percolationDim (Trace X Y ω) = 1 := by
  sorry

end OMA.S_burdzy_percolation_dimension_planar_brownian_trace
