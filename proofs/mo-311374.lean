import OMAStatements.S_mo_311374
import Mathlib

open Set MeasureTheory OMA.S_mo_311374

namespace OMA.P_mo_311374

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

private noncomputable def direction : Direction := ((Real.pi / 3 : ℝ) : Real.Angle)

private theorem direction_not_integer (m n : ℤ) :
    ¬ (Real.Angle.cos direction = (m : ℝ) / vectorLength m n ∧
      Real.Angle.sin direction = (n : ℝ) / vectorLength m n) := by
  rintro ⟨hm, hn⟩
  rw [direction, Real.Angle.cos_coe, Real.cos_pi_div_three] at hm
  rw [direction, Real.Angle.sin_coe, Real.sin_pi_div_three] at hn
  have hlen : vectorLength m n ≠ 0 := by
    intro hz
    rw [hz, div_zero] at hm
    norm_num at hm
  have hx := (eq_div_iff hlen).mp hm
  have hy := (eq_div_iff hlen).mp hn
  have hm0 : (m : ℝ) ≠ 0 := by
    intro hz
    apply hlen
    linarith
  have hratio : Real.sqrt 3 = (n : ℝ) / (m : ℝ) := by
    apply (eq_div_iff hm0).mpr
    calc
      Real.sqrt 3 * (m : ℝ) = (Real.sqrt 3 / 2) * vectorLength m n := by rw [← hx]; ring
      _ = (n : ℝ) := hy
  have hIrrational : Irrational (Real.sqrt 3) := by norm_num
  exact hIrrational.ne_rational n m hratio

private theorem measurable_offset (θ : Direction) : Measurable (embedOffset θ) :=
  continuous_const.prodMk continuous_id |>.measurable

private theorem measurable_translate (m n : ℤ) : Measurable (OMA.S_mo_311374.translate m n) := by
  apply Continuous.measurable
  exact continuous_fst.prodMk
    ((continuous_snd.add (continuous_const.mul (Real.Angle.continuous_cos.comp continuous_fst))).add
      (continuous_const.mul (Real.Angle.continuous_sin.comp continuous_fst)))

private theorem measurable_pencil (x y : ℝ) : MeasurableSet (pencil x y) := by
  apply IsClosed.measurableSet
  exact isClosed_eq continuous_snd
    ((continuous_const.mul (Real.Angle.continuous_cos.comp continuous_fst)).add
      (continuous_const.mul (Real.Angle.continuous_sin.comp continuous_fst)))

end OMA.P_mo_311374

open OMA.P_mo_311374 in
theorem OMA.solution : type_of% @OMA.S_mo_311374.main := by
  let : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let μ : Measure Cylinder := volume.map (embedOffset direction)
  refine ⟨μ, ?_, ?_, ?_, ?_, ?_⟩
  · let slice : Set Cylinder := {direction} ×ˢ univ
    have hs : MeasurableSet slice := (measurableSet_singleton direction).prod MeasurableSet.univ
    have hcircle : volume ({direction} : Set Direction) = 0 := by
      have hpi : 0 ≤ 2 * Real.pi := by positivity
      simpa [min_eq_right hpi] using
        (AddCircle.volume_closedBall (2 * Real.pi) (x := direction) 0)
    have hVol : (volume : Measure Cylinder) slice = 0 := by
      change Measure.prod volume volume ({direction} ×ˢ (univ : Set ℝ)) = 0
      rw [Measure.prod_prod, hcircle, zero_mul]
    have hμ : μ sliceᶜ = 0 := by
      rw [Measure.map_apply (measurable_offset direction) hs.compl]
      have hpre : embedOffset direction ⁻¹' sliceᶜ = ∅ := by
        ext t
        simp [slice, embedOffset]
      rw [hpre, measure_empty]
    exact (show (volume : Measure Cylinder).MutuallySingular μ from ⟨slice, hs, hVol, hμ⟩).symm
  · intro x y
    rw [Measure.map_apply (measurable_offset direction) (measurable_pencil x y)]
    change volume ({x * Real.Angle.cos direction + y * Real.Angle.sin direction} : Set ℝ) = 0
    exact measure_singleton _
  · intro K hK
    rw [Measure.map_apply (measurable_offset direction) hK.isClosed.measurableSet]
    exact lt_of_le_of_lt
      (measure_mono fun t ht => show t ∈ Prod.snd '' K from ⟨embedOffset direction t, ht, rfl⟩)
      ((hK.image continuous_snd).measure_lt_top (μ := (volume : Measure ℝ)))
  · intro m n
    dsimp only [μ]
    rw [Measure.map_map (measurable_translate m n) (measurable_offset direction)]
    let c : ℝ := (m : ℝ) * Real.Angle.cos direction + (n : ℝ) * Real.Angle.sin direction
    have hcomp : OMA.S_mo_311374.translate m n ∘ embedOffset direction =
        embedOffset direction ∘ (· + c) := by
      funext t
      simp [OMA.S_mo_311374.translate, embedOffset, c, add_assoc]
    have hshift : Measurable (fun t : ℝ => t + c) := measurable_id.add measurable_const
    have hvol : (volume : Measure ℝ).map (fun t => t + c) = volume :=
      map_add_right_eq_self volume c
    rw [hcomp, ← Measure.map_map (measurable_offset direction) hshift, hvol]
  · rintro ⟨m, n, θ, f, hdata, hsum⟩
    let test : Set Cylinder := {direction} ×ˢ Icc (0 : ℝ) 1
    have ht : MeasurableSet test := (measurableSet_singleton direction).prod measurableSet_Icc
    have hmass : μ test = 1 := by
      rw [Measure.map_apply (measurable_offset direction) ht]
      have hpre : embedOffset direction ⁻¹' test = Icc (0 : ℝ) 1 := by
        ext t
        simp [test, embedOffset]
      rw [hpre, Real.volume_Icc]
      norm_num
    rw [hsum, Measure.sum_apply _ ht] at hmass
    have hzero (i : ℕ) :
        ((volume.withDensity (fun t => ENNReal.ofReal (f i t))).map (embedOffset (θ i))) test = 0 := by
      have hθ : θ i ≠ direction := by
        intro heq
        apply direction_not_integer (m i) (n i)
        exact ⟨by simpa only [heq] using (hdata i).2.1,
          by simpa only [heq] using (hdata i).2.2.1⟩
      rw [Measure.map_apply (measurable_offset (θ i)) ht]
      have hpre : embedOffset (θ i) ⁻¹' test = ∅ := by
        ext t
        simp [test, embedOffset, hθ]
      rw [hpre, measure_empty]
    simp [hzero] at hmass
