import OMAStatements.S_arxiv_1809_10088

namespace OMA.R_arxiv_1809_10088_R1

open OMA.S_arxiv_1809_10088

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
      (c : Sym2 V → Fin k),
      Fintype.card V ^ 2 + 2 * Finset.univ.sup (classSize G c) < 4 * G.edgeFinset.card →
      HasNonMonoTriangle G c)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
      (c : Sym2 V → Fin k), 1 ≤ k →
      (∀ i, Fintype.card V ^ 2 < (4 * k - 2) * classSize G c i) →
      HasNonMonoTriangle G c)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1809_10088.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_arxiv_1809_10088_R1
