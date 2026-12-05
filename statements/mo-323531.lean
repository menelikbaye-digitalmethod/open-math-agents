import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.EMetricSpace.VariationOnFromTo
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.UnitInterval

/-!
# Modulus of image of a curve family in a rectangle

Source: https://mathoverflow.net/questions/323531

The rectangle is a closed subset of the complex plane. The two curve families are the
continuous paths in it joining the bottom to the top and the left to the right, respectively.
Their images under a map are obtained by composition. Modulus is the planar 2-modulus,
defined with Borel densities, Euclidean arc length, and Lebesgue area. As usual the
admissibility condition is tested on rectifiable curves.

Quasiconformality is expressed by the geometric modulus inequalities for curve families in
the rectangle. A continuous injection of this compact rectangle is a homeomorphism onto its
image. The maximal dilatation is the infimum of the finite factors in the modulus inequalities.

The length bounds are on the lengths needed to cross between the two pairs of sides.
They give a positive lower bound for every joining path and a finite upper bound on the
infimum of joining lengths. This also covers bounds on every path when such bounds are
given. The bounds may vary with the index, as in the affine example in the post.

For each sequence in the question the formalized conclusion asks for a factor tending to
zero that gives the displayed comparison at every index.
-/

namespace OMA.S_mo_323531

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

abbrev Curve (X : Type*) [TopologicalSpace X] := C(unitInterval, X)

/-- Extend the path to the real line, constantly beyond each endpoint. -/
noncomputable def extendCurve (c : Curve ℂ) (t : ℝ) : ℂ :=
  c (projIcc 0 1 zero_le_one t)

/-- Euclidean length with multiplicity, allowing infinite length. -/
noncomputable def curveLength (c : Curve ℂ) : ℝ≥0∞ :=
  eVariationOn (extendCurve c) univ

/-- The cumulative length of a rectifiable path defines its arc length measure. -/
noncomputable def arcLengthMeasure (c : Curve ℂ) (hc : curveLength c < ⊤) : Measure ℝ :=
  let hb : BoundedVariationOn (extendCurve c) univ := hc.ne
  let hv : Continuous (extendCurve c) := c.continuous.comp continuous_projIcc
  let F : StieltjesFunction ℝ :=
    { toFun := variationOnFromTo (extendCurve c) univ 0
      mono' := fun _ _ hxy =>
        variationOnFromTo.monotoneOn hb.locallyBoundedVariationOn (mem_univ _)
          (mem_univ _) (mem_univ _) hxy
      right_continuous' := fun _ =>
        hb.continuousWithinAt_variationOnFromTo_Ici hv.continuousWithinAt }
  F.measure

/-- Lebesgue area in real and imaginary coordinates. -/
noncomputable def planarArea : Measure (ℝ × ℝ) :=
  StieltjesFunction.id.measure.prod StieltjesFunction.id.measure

/-- The 2-modulus of a planar curve family. -/
noncomputable def curveModulus (Γ : Set (Curve ℂ)) : ℝ≥0∞ :=
  ⨅ (ρ : ℝ × ℝ → ℝ≥0∞) (_ : Measurable ρ)
    (_ : ∀ c ∈ Γ, ∀ hc : curveLength c < ⊤,
      1 ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ρ ((extendCurve c t).re, (extendCurve c t).im) ∂arcLengthMeasure c hc),
    ∫⁻ z, ρ z ^ 2 ∂planarArea

def rect (l h : ℝ) : Set ℂ :=
  {z | z.re ∈ Icc 0 l ∧ z.im ∈ Icc 0 h}

def verticalFamily (l h : ℝ) : Set (Curve ↥(rect l h)) :=
  {c | (c 0 : ℂ).im = 0 ∧ (c 1 : ℂ).im = h}

def horizontalFamily (l h : ℝ) : Set (Curve ↥(rect l h)) :=
  {c | (c 0 : ℂ).re = 0 ∧ (c 1 : ℂ).re = l}

def rectInclusion (l h : ℝ) : C(↥(rect l h), ℂ) :=
  ⟨Subtype.val, continuous_subtype_val⟩

def imageFamily {X : Type*} [TopologicalSpace X] (f : C(X, ℂ)) (Γ : Set (Curve X)) :
    Set (Curve ℂ) :=
  (fun c => f.comp c) '' Γ

/-- Geometric quasiconformal distortion with factor K. -/
def modulusDistortion (l h : ℝ) (f : C(↥(rect l h), ℂ)) (K : ℝ≥0) : Prop :=
  1 ≤ K ∧ ∀ Γ : Set (Curve ↥(rect l h)),
    curveModulus (imageFamily (rectInclusion l h) Γ) ≤
        (K : ℝ≥0∞) * curveModulus (imageFamily f Γ) ∧
    curveModulus (imageFamily f Γ) ≤
        (K : ℝ≥0∞) * curveModulus (imageFamily (rectInclusion l h) Γ)

noncomputable def dilatation (l h : ℝ) (f : C(↥(rect l h), ℂ)) : ℝ≥0∞ :=
  ⨅ (K : ℝ≥0) (_ : modulusDistortion l h f K), (K : ℝ≥0∞)

/-- Lower and upper bounds on the infimal arc length for a joining family. -/
def lengthBounds (Γ : Set (Curve ℂ)) (L U : ℝ≥0) : Prop :=
  0 < L ∧ (L : ℝ≥0∞) ≤ (⨅ c : Γ, curveLength (c : Curve ℂ)) ∧
    (⨅ c : Γ, curveLength (c : Curve ℂ)) ≤ (U : ℝ≥0∞)

theorem main :
    ∀ (l h : ℝ), 0 < l → 0 < h →
    ∀ (f : ℕ → C(↥(rect l h), ℂ)),
    (∀ n, Function.Injective (f n) ∧ ∃ K, modulusDistortion l h (f n) K) →
    Tendsto (fun n => dilatation l h (f n)) atTop (𝓝 ⊤) →
    Tendsto (fun n => curveModulus (imageFamily (f n) (verticalFamily l h))) atTop (𝓝 ⊤) →
    ∀ (Lv Uv Lh Uh : ℕ → ℝ≥0),
    (∀ n, lengthBounds (imageFamily (f n) (verticalFamily l h)) (Lv n) (Uv n) ∧
      lengthBounds (imageFamily (f n) (horizontalFamily l h)) (Lh n) (Uh n)) →
    ∃ b : ℕ → ℝ≥0, Tendsto b atTop (𝓝 0) ∧
      ∀ n, curveModulus (imageFamily (rectInclusion l h) (verticalFamily l h)) ≤
        (b n : ℝ≥0∞) * curveModulus (imageFamily (f n) (verticalFamily l h)) := by sorry

end OMA.S_mo_323531
