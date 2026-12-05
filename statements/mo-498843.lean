import Mathlib

/-!
# The distribution of reduced Laplacian determinants of labeled graphs

Source: https://mathoverflow.net/questions/498843
Credit: @romechenko

The coefficient of X^k counts connected simple graphs with the specified
cofactor k, for k > 0. The formula sums over nonempty families of labeled
spanning trees. Every edge in their union is forced, while the other
possible edges can be chosen independently.
-/

namespace OMA.S_mo_498843

open scoped BigOperators

noncomputable def cofactor {n : ℕ} (G : SimpleGraph (Fin (n + 1))) : ℤ := by
  classical
  exact ((G.lapMatrix ℤ).submatrix Fin.succ Fin.succ).det

noncomputable def connectedGraphs (n : ℕ) : Finset (SimpleGraph (Fin (n + 1))) := by
  classical
  exact Finset.univ.filter SimpleGraph.Connected

noncomputable def spanningTrees (n : ℕ) : Finset (SimpleGraph (Fin (n + 1))) := by
  classical
  exact Finset.univ.filter SimpleGraph.IsTree

noncomputable def usedEdges {n : ℕ} (F : Finset (SimpleGraph (Fin (n + 1)))) :
    Finset (Sym2 (Fin (n + 1))) := by
  classical
  exact F.biUnion fun G => G.edgeFinset

noncomputable def distributionPolynomial (n : ℕ) : Polynomial ℤ := by
  classical
  exact ∑ G ∈ connectedGraphs n, Polynomial.X ^ (cofactor G).toNat - 1

noncomputable def overlapPolynomial (n : ℕ) : Polynomial ℤ := by
  classical
  exact ∑ F ∈ (spanningTrees n).powerset.erase ∅,
    Polynomial.C (2 ^ ((n + 1).choose 2 - (usedEdges F).card) : ℤ) *
      (Polynomial.X - 1) ^ F.card

theorem main :
    ∀ n : ℕ,
      (∀ G ∈ connectedGraphs n, 0 < cofactor G) ∧
      distributionPolynomial n = overlapPolynomial n := by
  sorry

end OMA.S_mo_498843
