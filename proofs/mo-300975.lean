import OMAStatements.S_mo_300975

namespace OMA.X_mo_300975

open OMA.S_mo_300975 MeasureTheory

noncomputable def pointMass (x : ℝ) : momentMeasures :=
  ⟨VectorMeasure.dirac x 1, by
    intro f
    change MeasureTheory.Integrable (f.val : ℝ → ℝ) (VectorMeasure.dirac x (1 : ℝ)).variation
    rw [VectorMeasure.variation_dirac]
    simpa using integrable_dirac (a := x) (f := (f.val : ℝ → ℝ)) (by simp)⟩

theorem pairing_pointMass (x : ℝ) (f : growth) :
    pairing (pointMass x) f = f.val x := by
  change (VectorMeasure.dirac x (1 : ℝ)).integral (f.val : ℝ → ℝ)
      (ContinuousLinearMap.lsmul ℝ ℝ) = _
  rw [VectorMeasure.integral_dirac]
  simp

theorem pairing_separates : pairing.SeparatingRight := by
  intro f hf
  apply Subtype.ext
  ext x
  calc
    f.val x = pairing (pointMass x) f := (pairing_pointMass x f).symm
    _ = 0 := hf (pointMass x)
    _ = (0 : growth).val x := rfl

end OMA.X_mo_300975

open OMA.S_mo_300975 OMA.X_mo_300975

theorem OMA.solution : type_of% @OMA.S_mo_300975.main := by
  change Function.Bijective (WeakBilin.eval pairing)
  constructor
  · exact LinearMap.dualEmbedding_injective_of_separatingRight (𝕜 := ℝ)
      (E := momentMeasures) (F := growth) pairing pairing_separates
  · exact LinearMap.dualEmbedding_surjective (𝕜 := ℝ)
      (E := momentMeasures) (F := growth) pairing
