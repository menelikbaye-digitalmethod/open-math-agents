import OMAStatements.S_mo_489505
import Mathlib
open MeasureTheory Set
open scoped ENNReal
theorem OMA.solution : type_of% @OMA.S_mo_489505.main := by
  rintro ⟨a,b,c,ha,_,hb,_,hab,hc,h⟩
  have hz (t : ℝ) (ht : 0 < t) : μH[t] ({0} : Set ℝ) = 0 := by
    have hd : dimH ({0} : Set ℝ) < ENNReal.ofReal t := by simp [ht]
    simpa [Real.toNNReal_of_nonneg ht.le] using (hausdorffMeasure_of_dimH_lt (d := t.toNNReal) hd)
  let I := Icc (0:ℝ) 1
  have hi : μH[1] I = 1 := by simp [I, hausdorffMeasure_real, Real.volume_Icc]
  have hm : MeasurableSet I := measurableSet_Icc
  by_cases hp : 0 < a
  · have he := h {0} I (measurableSet_singleton _) hm
    have hf : Isometry (fun x : ℝ => ((0:ℝ),x)) := by intro x y; simp [Prod.edist_eq]
    have hg := hf.hausdorffMeasure_image (d := 1) (Or.inl (by norm_num)) I
    have hs : (fun x : ℝ => ((0:ℝ),x)) '' I = {0} ×ˢ I := by ext ⟨x,y⟩; simp [and_comm, eq_comm]
    rw [hs, hi, he, hz a hp] at hg
    simp at hg
  · have he := h I {0} hm (measurableSet_singleton _)
    have hf : Isometry (fun x : ℝ => (x,(0:ℝ))) := by intro x y; simp [Prod.edist_eq]
    have hg := hf.hausdorffMeasure_image (d := 1) (Or.inl (by norm_num)) I
    have hs : (fun x : ℝ => (x,(0:ℝ))) '' I = I ×ˢ {0} := by ext ⟨x,y⟩; simp [and_comm, eq_comm]
    rw [hs, hi, he, hz b (by linarith)] at hg
    simp at hg
