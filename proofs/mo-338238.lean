import OMAStatements.S_mo_338238
import Mathlib

open OMA.S_mo_338238

theorem OMA.solution : type_of% @OMA.S_mo_338238.main := by
  intro r v h0 h1
  obtain ⟨a, b⟩ := v
  simp only at h0 h1 ⊢
  have hA : 0 < r ^ 2 - a ^ 2 - b ^ 2 := by linarith
  set s := Real.sqrt (r ^ 2 - a ^ 2 - b ^ 2) with hs
  set t := Real.sqrt (a ^ 2 + b ^ 2) with ht
  have hs2 : s ^ 2 = r ^ 2 - a ^ 2 - b ^ 2 := Real.sq_sqrt hA.le
  have ht2 : t ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt h0.le
  have hs0 : 0 < s := Real.sqrt_pos.mpr hA
  have ht0 : 0 < t := Real.sqrt_pos.mpr h0
  have hfv : f r (a, b) = (s / t * (-b), s / t * a) := rfl
  have hnorm : (s / t * (-b)) ^ 2 + (s / t * a) ^ 2 = r ^ 2 - a ^ 2 - b ^ 2 := by
    field_simp
    nlinarith [hs2, ht2]
  refine ⟨?_, ?_, ?_⟩
  · rw [hfv]; simp only; ring
  · rw [hfv]; simp only; linarith [hnorm]
  · rw [hfv]
    have e1 : r ^ 2 - (s / t * (-b)) ^ 2 - (s / t * a) ^ 2 = t ^ 2 := by linarith [hnorm, ht2]
    have e2 : Real.sqrt (r ^ 2 - (s / t * (-b)) ^ 2 - (s / t * a) ^ 2) = t := by
      rw [e1]; exact Real.sqrt_sq ht0.le
    have e3 : Real.sqrt ((s / t * (-b)) ^ 2 + (s / t * a) ^ 2) = s := by
      rw [hnorm, ← hs]
    show (Real.sqrt (r ^ 2 - (s / t * (-b)) ^ 2 - (s / t * a) ^ 2) /
        Real.sqrt ((s / t * (-b)) ^ 2 + (s / t * a) ^ 2) * (-(s / t * a)),
      Real.sqrt (r ^ 2 - (s / t * (-b)) ^ 2 - (s / t * a) ^ 2) /
        Real.sqrt ((s / t * (-b)) ^ 2 + (s / t * a) ^ 2) * (s / t * (-b))) = (-a, -b)
    rw [e2, e3]
    ext
    · simp only; field_simp
    · simp only; field_simp
