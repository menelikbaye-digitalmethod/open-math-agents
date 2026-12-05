-- Credit: @zhibuzhibu
import OMAStatements.S_mo_510255
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

namespace OMA.Work

open MeasureTheory Filter
open OMA.S_mo_510255
open scoped Topology

universe u

instance lifted_locallyCompact : LocallyCompactSpace (ULift.{u} ℝ) :=
  Topology.IsClosedEmbedding.uliftDown.locallyCompactSpace

noncomputable def liftedHaar : Measure (ULift.{u} ℝ) :=
  volume.map (MeasurableEquiv.ulift.symm : ℝ ≃ᵐ ULift.{u} ℝ)

lemma liftedHaar_isAddHaarMeasure : liftedHaar.{u}.IsAddHaarMeasure := by
  exact (AddEquiv.ulift : ULift.{u} ℝ ≃+ ℝ).symm.isAddHaarMeasure_map
    (volume : Measure ℝ) continuous_uliftUp continuous_uliftDown

lemma liftedHaar_regular : liftedHaar.{u}.Regular := by
  exact Measure.Regular.map (μ := (volume : Measure ℝ))
    (Homeomorph.ulift.symm : ℝ ≃ₜ ULift.{u} ℝ)

lemma lifted_dirac_regular :
    (VectorMeasure.dirac (0 : ULift.{u} ℝ) (1 : ℂ)).variation.Regular := by
  simp only [VectorMeasure.variation_dirac, enorm_one, one_smul]
  have hm := Measure.Regular.map (μ := Measure.dirac (0 : ℝ))
    (Homeomorph.ulift.symm : ℝ ≃ₜ ULift.{u} ℝ)
  change (Measure.map (ULift.up : ℝ → ULift.{u} ℝ) (Measure.dirac 0)).Regular at hm
  have hz : (ULift.up (0 : ℝ) : ULift.{u} ℝ) = 0 := by
    apply ULift.ext
    rfl
  rw [Measure.map_dirac' measurable_up, hz] at hm
  exact hm

noncomputable def frequencyCharacter (t : ℝ) : Dual (ULift.{u} ℝ) :=
  ⟨⟨fun x => Real.fourierChar (x.down * t),
    Real.continuous_fourierChar.comp (continuous_uliftDown.mul continuous_const)⟩,
    by
      intro x y
      change Real.fourierChar ((x.down + y.down) * t) =
        Real.fourierChar (x.down * t) * Real.fourierChar (y.down * t)
      rw [add_mul, AddChar.map_add_eq_mul]⟩

lemma frequencyCharacter_kernel (t : ℝ) (x : ULift.{u} ℝ) :
    fourierKernel (frequencyCharacter t) x =
      (Real.fourierChar (-(x.down * t)) : ℂ) := by
  change (↑((Real.fourierChar (x.down * t))⁻¹) : ℂ) = _
  rw [AddChar.map_neg_eq_inv]

lemma dirac_transform (t : ℝ) :
    fourierStieltjes (VectorMeasure.dirac (0 : ULift.{u} ℝ) (1 : ℂ))
      (frequencyCharacter t) = 1 := by
  simp [fourierStieltjes, complexIntegral, fourierKernel, frequencyCharacter]

lemma dirac_no_second_transform :
    ¬ HasSecondTransformOfEqualNorm liftedHaar.{u}
      (VectorMeasure.dirac (0 : ULift.{u} ℝ) (1 : ℂ)) := by
  rintro ⟨h, _, htransform, _⟩
  have hconstant (t : ℝ) :
      (∫ x : ℝ, Real.fourierChar (-(x * t)) • h (ULift.up x)) = 1 := by
    have ht := (htransform (frequencyCharacter t)).trans (dirac_transform t)
    change (∫ x, fourierKernel (frequencyCharacter t) x * h x
      ∂volume.map (MeasurableEquiv.ulift.symm : ℝ ≃ᵐ ULift.{u} ℝ)) = 1 at ht
    rw [integral_map_equiv] at ht
    simpa [frequencyCharacter_kernel, Circle.smul_def, smul_eq_mul,
      MeasurableEquiv.ulift, Equiv.ulift] using ht
  have hzero := Real.tendsto_integral_exp_smul_cocompact (fun x => h (ULift.up x))
  simp only [hconstant] at hzero
  have hbad : (1 : ℂ) = 0 :=
    tendsto_nhds_unique tendsto_const_nhds hzero
  exact one_ne_zero hbad

end OMA.Work

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_510255.main) := by
  intro hmain
  apply OMA.Work.dirac_no_second_transform
  exact (hmain (ULift ℝ)).2 OMA.Work.liftedHaar
    OMA.Work.liftedHaar_isAddHaarMeasure OMA.Work.liftedHaar_regular
    (MeasureTheory.VectorMeasure.dirac (0 : ULift ℝ) (1 : ℂ))
    (by infer_instance) OMA.Work.lifted_dirac_regular
