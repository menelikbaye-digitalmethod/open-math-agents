import Mathlib

/-!
# Extended adjoint of Volterra operator

Source: https://mathoverflow.net/questions/415689
Credit: @Andyi955

Let V be the Volterra operator on L^2([0, 1]), defined by
(V f)(x) = ∫_0^x f(t) dt for a.e. x in [0, 1], and let V^* be its Hilbert space
adjoint on L^2([0, 1]). Does there exist a nonzero bounded linear operator X on
L^2([0, 1]) such that V X = X V^*?

To ensure non-vacuity, the statement asserts both the existence of the bounded
Volterra operator V on L^2([0, 1]) and that for every (hence the unique) such V
there exists a nonzero bounded linear operator X with V ∘L X = X ∘L V^*.
-/

open MeasureTheory

namespace OMA.S_mo_415689

/-- Lebesgue measure restricted to the unit interval `[0, 1]`. -/
noncomputable abbrev unitMeasure : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

/-- The complex Hilbert space `L^2([0, 1])`. -/
noncomputable abbrev L2Unit := Lp ℂ 2 unitMeasure

/-- Predicate asserting that a bounded linear operator `V` on `L^2([0, 1])` is the
Volterra integration operator `(V f)(x) = ∫ t in 0..x, f t`. -/
def IsVolterra (V : L2Unit →L[ℂ] L2Unit) : Prop :=
  ∀ f : L2Unit,
    (V f : ℝ → ℂ) =ᵐ[unitMeasure] fun x => ∫ t in (0 : ℝ)..x, (f : ℝ → ℂ) t

theorem main :
    (∃ V : L2Unit →L[ℂ] L2Unit, IsVolterra V) ∧
    ∀ V : L2Unit →L[ℂ] L2Unit, IsVolterra V →
      ∃ X : L2Unit →L[ℂ] L2Unit,
        X ≠ 0 ∧ V.comp X = X.comp V.adjoint := by
  sorry

end OMA.S_mo_415689
