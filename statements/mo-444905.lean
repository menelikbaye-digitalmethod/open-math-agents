import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Support

/-!
# The image of the Sobolev limit can extend beyond the varifold support

Use the plane in R³ with third coordinate zero. A multiplicity-one planar
varifold with this fixed tangent has weight the restriction of planar
Lebesgue measure to its image. Its support is the support of that weight,
embedded in the plane. We therefore encode the example in planar coordinates.

The smooth maps converge with their first derivative uniformly on the bounded
open rectangle. This implies strong W¹ᵖ convergence for every p, including
p = ∞. The nonzero limiting weight is supported by an open region. The
difference of the weights is positive and its mass is at most 8t, which is
the total variation estimate. Setting t = 1/(k+1) gives both convergences in
the question. A point of the limiting map's image lies outside the support.

Question: sobol.
Source: https://mathoverflow.net/questions/444905
Formalization: Maurizio Parton with Codex.
-/

open Set MeasureTheory
open scoped ContDiff

namespace OMA.S_mo_444905

abbrev Plane := ℝ × ℝ

def domain : Set Plane := Ioo (-2 : ℝ) 2 ×ˢ Ioo (-1 : ℝ) 1

noncomputable def flatten (t : ℝ) (x : Plane) : Plane :=
  (x.1, (Real.smoothTransition x.1 + t) * x.2)

def strip (t : ℝ) : Set Plane :=
  {z | z.1 ∈ Ioo (-2 : ℝ) 2 ∧ |z.2| < Real.smoothTransition z.1 + t}

theorem main :
    IsOpen domain ∧ IsConnected domain ∧
    (∀ t : ℝ, IsOpen (strip t) ∧ ContDiff ℝ ∞ (flatten t)) ∧
    (∀ t > 0, Function.Injective (flatten t) ∧ flatten t '' domain = strip t ∧
      strip 0 ⊆ strip t ∧ volume (strip t \ strip 0) ≤ ENNReal.ofReal (8 * t)) ∧
    (∀ t ≥ 0, volume (strip t) < ⊤) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ t ≥ 0, ∀ x ∈ domain,
      ‖flatten t x - flatten 0 x‖ ≤ C * t ∧
        ‖fderiv ℝ (flatten t) x - fderiv ℝ (flatten 0) x‖ ≤ C * t) ∧
    0 < volume (strip 0) ∧
    ∃ z, z ∈ flatten 0 '' domain ∧ z ∉ ((volume : Measure Plane).restrict (strip 0)).support := by
  sorry

end OMA.S_mo_444905
