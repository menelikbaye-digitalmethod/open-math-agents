import OMAStatements.S_mo_422159
import Mathlib
open FirstOrder FirstOrder.Language Filter
 theorem OMA.solution : type_of% @OMA.S_mo_422159.main := by
  classical
  intro L T φ H
  push_neg at H
  choose M n str h k using H
  letI := n
  letI := str
  let U : Ultrafilter (Finset T) := Ultrafilter.of atTop
  refine ⟨M, n, str, U, ?_, ?_⟩
  · constructor
    intro a ha
    rw [Ultraproduct.sentence_realize]
    apply (Ultrafilter.of_le atTop)
    filter_upwards [eventually_ge_atTop ({⟨a,ha⟩} : Finset T)] with s hs
    exact h s ⟨a,ha⟩ (hs (by simp))
  · rw [Ultraproduct.sentence_realize]
    simp [k]
    exact NeBot.ne'
