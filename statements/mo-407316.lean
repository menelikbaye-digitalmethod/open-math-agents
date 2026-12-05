import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Cut continuity of two-root homomorphism densities

The cut norm on the output tests all rectangles in the two root coordinates.
The unit interval is represented by restriction of real Lebesgue measure. The
kernel's real-domain extension is irrelevant to the integrals.

Source: https://mathoverflow.net/questions/407316.
-/

open MeasureTheory Set

namespace OMA.S_mo_407316

noncomputable def intervalMeasure : Measure ℝ :=
  volume.restrict (Icc 0 1)

structure Kernel where
  value : ℝ × ℝ → ℝ
  measurable_value : Measurable value
  symmetric_value : ∀ x y, value (x, y) = value (y, x)
  abs_value_le_one : ∀ x, |value x| ≤ 1

def edgeFactor {V : Type} (W : Kernel) (x : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v => W.value (x u, x v), fun u v => W.symmetric_value (x u) (x v)⟩

noncomputable def rootedDensity {V : Type} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [Fintype F.edgeSet] (R : Finset V) (W : Kernel)
    (x : {v // v ∈ R} → ℝ) : ℝ :=
  ∫ y : {v // v ∉ R} → ℝ,
    ∏ e ∈ F.edgeFinset,
      edgeFactor W ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : V => ℝ)
        (fun v => v ∈ R)).symm (x, y)) e
    ∂Measure.pi (fun _ => intervalMeasure)

def rectBound (D : ℝ × ℝ → ℝ) (c : ℝ) : Prop :=
  ∀ S T : Set ℝ, MeasurableSet S → MeasurableSet T →
    |∫ z in S ×ˢ T, D z ∂intervalMeasure.prod intervalMeasure| ≤ c

theorem main :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (F : SimpleGraph V) [Fintype F.edgeSet]
      (R : Finset V), R.card = 2 → ∀ (U W : Kernel) (c : ℝ),
      rectBound (fun z => U.value z - W.value z) c →
      ∀ (B : {v // v ∈ R} → Set ℝ), (∀ r, MeasurableSet (B r)) →
        |∫ x in Set.pi Set.univ B,
          rootedDensity F R U x - rootedDensity F R W x
          ∂Measure.pi (fun _ => intervalMeasure)| ≤ 4 * F.edgeFinset.card * c := by
  sorry

end OMA.S_mo_407316

