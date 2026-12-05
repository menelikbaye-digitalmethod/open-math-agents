import OMAStatements.S_arxiv_2404_11393
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_11393.main := by
  intro V G Ω hc T hT hp
  refine ⟨hT, ?_⟩
  by_cases h : (↑T : Set V) ⊆ Ω
  · exact Or.inl h
  · right
    obtain ⟨w, hwT, hwΩ⟩ := Set.not_subset.mp h
    intro a ha b hb hab
    rcases hp ha hb hab with h1 | ⟨haΩ, hbΩ⟩
    · exact h1
    · by_contra hn
      have hwa : w ≠ a := fun e => hwΩ (e ▸ haΩ)
      have hwb : w ≠ b := fun e => hwΩ (e ▸ hbΩ)
      have h1 : G.Adj a w := by
        rcases hp ha hwT (Ne.symm hwa) with h | h
        · exact h
        · exact absurd h.2 hwΩ
      have h2 : G.Adj w b := by
        rcases hp hwT hb hwb with h | h
        · exact h
        · exact absurd h.1 hwΩ
      exact hwΩ (hc haΩ hbΩ hab h1 h2 hn)
