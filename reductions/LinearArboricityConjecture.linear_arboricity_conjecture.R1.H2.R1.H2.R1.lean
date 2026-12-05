import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_R1_H2_R1

-- Reduction LinearArboricityConjecture.linear_arboricity_conjecture.R1.H2.R1.H2.R1 of step LinearArboricityConjecture.linear_arboricity_conjecture.R1.H2.R1.H2
-- Credit: @yongukpark
--
-- Maximum degree at most 5 gives three linear forests, following the route recorded by Guldan
-- (The linear arboricity of 10-regular graphs, Math. Slovaca 36 (1986), Theorem 2 and its use):
-- peel off one linear forest so that what is left has maximum degree at most 4 and its vertices of
-- degree 4 are sparse, then apply Enomoto's theorem to the rest.
--   H1 (peeling): every graph of maximum degree at most 5 contains a linear forest F such that
--       G \ F has maximum degree at most 4 and every vertex of degree 4 in G \ F has at most one
--       neighbour of degree 4 in G \ F. (A linear forest with the most edges among those meeting
--       every vertex of degree 5 works: two of its path ends in different paths are never adjacent.)
--   H2 (Enomoto 1981, quoted as Theorem 2 by Guldan): a graph of maximum degree at most 4 in which
--       every vertex of degree 4 has at most one neighbour of degree 4 is the union of two linear
--       forests.
-- main: F from H1, two forests for G \ F from H2, and F put first.

namespace OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R1_H2_R1_H2_R1

open LinearArboricityConjecture

/-- Peeling: a linear forest whose removal leaves maximum degree at most 4 with sparse
vertices of degree 4. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    (∀ v, (G.neighborSet v).ncard ≤ 5) →
    ∃ F : SimpleGraph V, F ≤ G ∧ IsLinearForest F ∧
      (∀ v, ((G \ F).neighborSet v).ncard ≤ 4) ∧
      ∀ v w₁ w₂, ((G \ F).neighborSet v).ncard = 4 →
        (G \ F).Adj v w₁ → (G \ F).Adj v w₂ →
        ((G \ F).neighborSet w₁).ncard = 4 → ((G \ F).neighborSet w₂).ncard = 4 → w₁ = w₂

/-- Enomoto's theorem: maximum degree at most 4 with sparse vertices of degree 4 gives two
linear forests. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    (∀ v, (G.neighborSet v).ncard ≤ 4) →
    (∀ v w₁ w₂, (G.neighborSet v).ncard = 4 → G.Adj v w₁ → G.Adj v w₂ →
      (G.neighborSet w₁).ncard = 4 → (G.neighborSet w₂).ncard = 4 → w₁ = w₂) →
    HasLinearForestDecomposition G 2

theorem main : H1 → H2 → OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 V _ G hG
  obtain ⟨F, hFG, hF, hdeg, hsparse⟩ := h1 G hG
  exact OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R1_H2_R1.hasLinearForestDecomposition_add_forest
    G F hFG hF 2 (h2 (G \ F) hdeg hsparse)

end OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R1_H2_R1_H2_R1
