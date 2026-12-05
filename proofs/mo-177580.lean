import OMAStatements.S_mo_177580
import Mathlib
open OMA.S_mo_177580 Polynomial
theorem OMA.solution : type_of% @OMA.S_mo_177580.main := by
  have ht : t ∈ J := Ideal.subset_span (by simp)
  have hs : t - 2 ∈ J := Ideal.subset_span (by simp)
  have h2 : (2:R) ∈ J := by simpa using J.sub_mem ht hs
  refine ⟨le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_), ?_, ?_⟩
  · intro x hx
    have ha : t ∈ Ideal.span ({2,t} : Set R) := Ideal.subset_span (by simp)
    have hb : (2:R) ∈ Ideal.span ({2,t} : Set R) := Ideal.subset_span (by simp)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact Ideal.sub_mem _ ha hb
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact h2
    · exact ht
  · have hm : (t * (t - 2)).Monic := monic_X.mul (by simpa using (monic_X_sub_C (2:ℤ)))
    let b := AdjoinRoot.powerBasis' hm
    letI := Module.Free.of_basis b.basis
    infer_instance
  · intro hf
    let f : R →+* ZMod 2 := eval₂RingHom (Int.castRingHom _) 0
    have hj : J ≤ RingHom.ker f := Ideal.span_le.mpr (by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> norm_num [f,t,RingHom.mem_ker] <;> decide)
    have hn : (1 : R ⧸ J) ≠ 0 := by
      intro h
      have hh : (1:R) ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using h)
      have := hj hh
      simpa [RingHom.mem_ker] using this
    have hz : (2:ℤ) • (1:R ⧸ J) = 0 := by
      have e := Ideal.Quotient.eq_zero_iff_mem.mpr h2
      rw [map_ofNat] at e
      simpa using e
    exact hn ((smul_eq_zero.mp hz).resolve_left (by decide))
