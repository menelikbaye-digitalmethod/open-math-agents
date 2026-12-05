import OMAStatements.S_arxiv_2310_06742
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_06742.main := by
  intro X M Y A _ _ _ _ π Q W d _ _ _ _ _
  refine ⟨?_, ?_⟩
  · have h : ∀ y : Y, ∃ a : A, Finset.univ.inf' Finset.univ_nonempty
        (fun a => ∑ x, d x a * W (Q x) y * π x) = ∑ x, d x a * W (Q x) y * π x := by
      intro y
      obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := A))
        (fun a => ∑ x, d x a * W (Q x) y * π x)
      exact ⟨a, ha⟩
    choose g hg using h
    exact ⟨g, Finset.sum_congr rfl fun y _ => (hg y).symm⟩
  · rintro _ ⟨g, rfl⟩
    exact Finset.sum_le_sum fun y _ => Finset.inf'_le _ (Finset.mem_univ _)
