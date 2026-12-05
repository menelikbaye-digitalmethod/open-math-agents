import OMAStatements.S_arxiv_2608_03281

namespace OMA.R_arxiv_2608_03281_R1

open OMA.S_arxiv_2608_03281

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ (n : ℕ) (a b c : YoungDiagram), 16 ≤ n → IsMaximizer n a b c →
      a ≤ b ∧ b ≤ c ∧ RemovesOnlyCorners a b)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ (n : ℕ) (a b c a' b' c' : YoungDiagram), 28 ≤ n →
      IsMaximizer n a b c → IsMaximizer n a' b' c' →
      SameUpToSymmetry a b c a' b' c')

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2608_03281.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_arxiv_2608_03281_R1
