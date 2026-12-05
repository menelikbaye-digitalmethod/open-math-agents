import OMAStatements.S_arxiv_2503_13692
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_13692.main := by
  intro A B _ M hminor
  funext n
  ext f
  simp only [OMA.S_arxiv_2503_13692.projectionPol, OMA.S_arxiv_2503_13692.Preserves,
    OMA.S_arxiv_2503_13692.projections, Set.mem_setOf_eq]
  constructor
  · intro hf k r hr
    choose α hα using hr
    have h : (fun y => f (fun i => r i y)) = fun x => f (x ∘ α) := by
      funext y
      congr 1
      funext i
      rw [← hα i]
      rfl
    rw [h]
    exact hminor n k f hf α
  · intro h
    have := h n (fun i x => x i) (fun i => ⟨i, rfl⟩)
    simpa using this
