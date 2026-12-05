import OMAStatements.S_mo_250321

-- Problem: Distribution of the k-core of a random graph
-- Credit: @Rexarrior
-- Uses the four-cycle argument also present in the previously merged proof.
open OMA.S_mo_250321

private abbrev S := (Finset.univ : Finset (V 4))
private def C : E 4 := {(0,1),(1,2),(2,3),(0,3)}

private lemma pos (P : E 4 → Prop) [DecidablePred P] (h : P C) : 0 < event (1/2) P :=
  Finset.sum_pos' (fun _ _ => by unfold mass; positivity)
    ⟨C, Finset.mem_filter.mpr ⟨by decide, h⟩, by unfold mass; positivity⟩

set_option maxRecDepth 8192 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_250321.main) := by
  intro law
  have hp := pos (fun G => core G = S) (by decide)
  obtain ⟨q, _, _, h⟩ := law 4 (1/2) (by norm_num) (by norm_num) S hp
  have ec : (edges S).card = 6 := by decide
  have empty := h ∅ (by simp)
  have noEmpty : (graphs 4).filter (fun G => core G = S ∧ induced G S = ∅) = ∅ := by decide
  rw [event, noEmpty, Finset.sum_empty] at empty
  simp [mass, ec] at empty
  have := empty.resolve_left (by simpa using hp.ne')
  obtain rfl : q = 1 := by linarith
  have cycle := h C (by decide)
  have hc := pos (fun G => core G = S ∧ induced G S = C) (by decide)
  norm_num [mass, ec, show C.card = 4 by decide] at cycle
  linarith
