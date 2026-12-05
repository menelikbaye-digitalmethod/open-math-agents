import OMAStatements.S_arxiv_2108_10498
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2108_10498.main := by
  intro V R _ _ _ valence m n _ _
  funext coeff S
  simp only [Function.comp, OMA.S_arxiv_2108_10498.hollow]
  have key : ∀ (a b : ℕ) (T : Finset V),
      (∑ v, if v ∈ T ∧ valence v = a then
        (∑ w, if w ∈ T.erase v ∧ valence w = b then coeff ((T.erase v).erase w) else 0) else 0)
      = ∑ v, ∑ w, if (v ∈ T ∧ w ∈ T ∧ v ≠ w) ∧ (valence v = a ∧ valence w = b)
          then coeff ((T.erase v).erase w) else 0 := by
    intro a b T
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs with h
    · refine Finset.sum_congr rfl fun w _ => ?_
      simp only [Finset.mem_erase]
      by_cases h2 : w ≠ v ∧ w ∈ T ∧ valence w = b
      · rw [if_pos (by tauto), if_pos (by obtain ⟨h3, h4, h5⟩ := h2; exact ⟨⟨h.1, h4, fun e => h3 e.symm⟩, h.2, h5⟩)]
      · rw [if_neg (by tauto), if_neg (by intro hh; apply h2; exact ⟨fun e => hh.1.2.2 e.symm, hh.1.2.1, hh.2.2⟩)]
    · symm
      refine Finset.sum_eq_zero fun w _ => ?_
      rw [if_neg (by intro hh; exact h ⟨hh.1.1, hh.2.1⟩)]
  rw [key, key, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.erase_right_comm]
  by_cases hc : (w ∈ S ∧ v ∈ S ∧ w ≠ v) ∧ (valence w = m ∧ valence v = n)
  · rw [if_pos hc, if_pos (by obtain ⟨⟨a1, a2, a3⟩, b1, b2⟩ := hc; exact ⟨⟨a2, a1, fun e => a3 e.symm⟩, b2, b1⟩)]
  · rw [if_neg hc, if_neg (by rintro ⟨⟨a1, a2, a3⟩, b1, b2⟩; exact hc ⟨⟨a2, a1, fun e => a3 e.symm⟩, b2, b1⟩)]
