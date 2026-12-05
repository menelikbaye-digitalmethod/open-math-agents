import OMAStatements.S_mo_469831
import Mathlib
open OMA.S_mo_469831
private def L : P →L[ℝ] P := ((ContinuousLinearMap.fst ℝ ℝ ℝ) + ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
private def K : P →L[ℝ] P := ((ContinuousLinearMap.fst ℝ ℝ ℝ) - ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
private def chart : P ≃ P where
 toFun := L
 invFun := K
 left_inv p := by ext <;> simp [L,K]
 right_inv p := by ext <;> simp [L,K]
theorem OMA.solution : type_of% @OMA.S_mo_469831.main := by
 refine ⟨chart, L.map_zero, fun n => ⟨L.contDiff, K.contDiff⟩, ?_, ?_, ?_, ?_, (1,1), ?_⟩
 · intro p q h t
   change p.1 + p.2 = q.1 + q.2 at h
   change p.1 + t * (q.1-p.1) + (p.2 + t * (q.2-p.2)) = p.1+p.2
   linear_combination -t*h
 · intro p q h t
   change p.2 = q.2 at h
   change p.2 + t * (q.2-p.2) = p.2
   rw [h]; ring
 · constructor
   · intro a p q h
     change p.1 + p.2 = q.1 + q.2 at h
     change a.1+p.1+(a.2+p.2) = a.1+q.1+(a.2+q.2)
     linarith
   · intro x y
     refine ⟨(y-x,0), ?_⟩
     intro p h
     change p.1+p.2 = x at h
     change y-x+p.1+(0+p.2) = y
     linarith
 · constructor
   · intro a p q h
     change p.2 = q.2 at h
     change a.2+p.2 = a.2+q.2
     rw [h]
   · intro x y
     refine ⟨(0,y-x), ?_⟩
     intro p h
     change p.2 = x at h
     change y-x+p.2 = y
     linarith
 · change OMA.S_mo_469831.sq (fderiv ℝ K 0 (1,1)) ≠ OMA.S_mo_469831.sq (fderiv ℝ K 0 (1,0)) + OMA.S_mo_469831.sq (fderiv ℝ K 0 (0,1))
   rw [K.fderiv]
   norm_num [OMA.S_mo_469831.sq,K]
