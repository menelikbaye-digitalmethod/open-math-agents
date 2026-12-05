import OMAStatements.S_mo_472112
import Mathlib

open OMA.S_mo_472112

theorem OMA.solution : type_of% @OMA.S_mo_472112.main := by
  intro p d hd a ha P evalTop
  have he : P.support.filter (fun e => pontryaginDegree e = 2 * d - 1) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e hm
    have h := (Finset.mem_filter.mp hm).2
    unfold pontryaginDegree at h
    omega
  simp [topPart, he]
