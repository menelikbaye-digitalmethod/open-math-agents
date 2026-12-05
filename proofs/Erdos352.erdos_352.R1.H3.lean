import OMAReductions.R_Erdos352_erdos_352_R1
import Mathlib

/-! A finite-area criterion from the vertical projection and horizontal fibres. -/

open MeasureTheory Affine EuclideanGeometry Set
open scoped ENNReal EuclideanGeometry
namespace Projection
noncomputable section

def point (x y : ℝ) : ℝ² := WithLp.toLp 2 ![x,y]
def HasUnit (A : Set ℝ²) := ∃ t : Affine.Triangle ℝ ℝ²,
  (∀ i : Fin 3, t.points i ∈ A) ∧ triangle_area (t.points 0) (t.points 1) (t.points 2) = 1

lemma horizontal_triangle {A : Set ℝ²} {x x' y v h : ℝ}
    (p : point x y ∈ A) (q : point x' y ∈ A) (s : point v h ∈ A)
    (eq : (x'-x)*(h-y) = 2) : HasUnit A := by
  let P := point x y
  let Q := point x' y
  let R := point v h
  have area : triangle_area P Q R = 1 := by
    rw [triangle_area_eq_det, Matrix.det_fin_three]
    change (x*y*1-x*h*1-x'*y*1+x'*h*1+v*y*1-v*y*1)/2 = 1
    linear_combination eq / 2
  have ai : AffineIndependent ℝ ![P,Q,R] := by
    apply affineIndependent_iff_not_collinear_set.mpr
    intro col
    have hcol := (collinear_iff_of_mem (p₀ := P) (by simp : P ∈ ({P,Q,R} : Set ℝ²))).mp col
    obtain ⟨w,hw⟩ := hcol
    obtain ⟨k,hk⟩ := hw Q (by simp)
    obtain ⟨l,hl⟩ := hw R (by simp)
    have hz : triangle_area Q R P = 0 := by
      unfold triangle_area
      rw [hk,hl]
      simp
    rw [triangle_area_eq_det,Matrix.det_fin_three] at hz
    change (x'*h*1-x'*y*1-v*y*1+v*y*1+x*y*1-x*h*1)/2=0 at hz
    linarith [eq]
  refine ⟨⟨![P,Q,R],ai⟩, ?_,area⟩
  intro i
  fin_cases i
  · exact p
  · exact q
  · exact s

lemma fiber_gap {A : Set ℝ²} {lo hi y x x' : ℝ} (lt : lo < hi)
    (full : ∀ h ∈ Ioo lo hi, ∃ v, point v h ∈ A)
    (bounds : y ∈ Icc lo hi) (p : point x y ∈ A) (q : point x' y ∈ A)
    (gap : 4/(hi-lo) < x'-x) : HasUnit A := by
  have hw : 0 < hi-lo := sub_pos.mpr lt
  have hd : 0 < x'-x := (by positivity : 0 < 4/(hi-lo)).trans gap
  have small : 2/(x'-x) < (hi-lo)/2 := by
    apply (div_lt_iff₀ hd).mpr
    linarith [(div_lt_iff₀ hw).mp gap]
  have pos : 0 < 2/(x'-x) := by positivity
  by_cases side : y ≤ (hi+lo)/2
  · have h : y+2/(x'-x) ∈ Ioo lo hi :=
      ⟨by linarith [bounds.1],by linarith⟩
    obtain ⟨v,hv⟩ := full _ h
    apply horizontal_triangle p q hv
    field_simp
    ring
  · have h : y-2/(x'-x) ∈ Ioo lo hi :=
      ⟨by linarith,by linarith [bounds.2]⟩
    obtain ⟨v,hv⟩ := full _ h
    apply horizontal_triangle q p hv
    field_simp
    ring

/-- Every measurable set with interval vertical projection and planar measure greater
than four contains a unit-area triangle. Endpoints of the projection may be missing. -/
theorem interval_projection {A : Set ℝ²} (meas : MeasurableSet A) {lo hi : ℝ}
    (lt : lo < hi) (full : ∀ h ∈ Ioo lo hi, ∃ v, point v h ∈ A)
    (inside : ∀ p ∈ A, p 1 ∈ Icc lo hi)
    (large : 4 < volume A) : HasUnit A := by
  classical
  by_contra no
  let W := 4/(hi-lo)
  have hw : 0 < hi-lo := sub_pos.mpr lt
  have pos : 0 ≤ W := by dsimp [W]; positivity
  let S : Set (ℝ × ℝ) := (fun p => point p.1 p.2) ⁻¹' A
  have mp : MeasurePreserving (fun p : ℝ × ℝ => point p.1 p.2) volume volume :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
  have ms : MeasurableSet S := mp.measurable meas
  have slices (y : ℝ) : volume ((fun x : ℝ => (x,y)) ⁻¹' S) ≤
      (Icc lo hi).indicator (fun _ => ENNReal.ofReal W) y := by
    by_cases ex : ∃ u, point u y ∈ A
    · obtain ⟨u,hu⟩ := ex
      have hy : y ∈ Icc lo hi := inside _ hu
      rw [indicator_of_mem hy]
      apply (Real.volume_le_diam _).trans
      apply Metric.ediam_le_iff.mpr
      intro x hx z hz
      have hx' : point x y ∈ A := hx
      have hz' : point z y ∈ A := hz
      have l : ¬ W < z-x := fun h => no (fiber_gap lt full hy hx' hz' h)
      have r : ¬ W < x-z := fun h => no (fiber_gap lt full hy hz' hx' h)
      rw [edist_dist,Real.dist_eq]
      apply ENNReal.ofReal_le_ofReal
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    · have empty : ((fun x : ℝ => (x,y)) ⁻¹' S) = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun x hx => ex ⟨x,hx⟩
      rw [empty,measure_empty]
      exact bot_le
  have b := lintegral_mono (μ := (volume : Measure ℝ)) slices
  have vS : volume S = volume A := mp.measure_preimage meas.nullMeasurableSet
  rw [← vS,Measure.volume_eq_prod,Measure.prod_apply_symm ms] at large
  rw [lintegral_indicator measurableSet_Icc, setLIntegral_const,Real.volume_Icc] at b
  have mul : ENNReal.ofReal W*ENNReal.ofReal (hi-lo) = 4 := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    have h : W*(hi-lo)=4 := by dsimp [W];field_simp
    norm_num [h]
  exact (not_lt_of_ge (b.trans_eq mul)) large

end
end Projection

theorem OMA.solution : OMA.R_Erdos352_erdos_352_R1.H3 := by
  intro A meas proj large
  obtain ⟨lo,hi,lt,inside,full⟩ := proj
  exact Projection.interval_projection meas lt full inside large
