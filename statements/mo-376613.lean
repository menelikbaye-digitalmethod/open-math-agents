import Mathlib

/-!
# Is equality of chromatic symmetric functions of trees in P?

Source: https://mathoverflow.net/questions/376613
Credit: @romechenko

A chromatic symmetric function is determined by its restrictions to
each finite initial set of variables. The input is a pair of finite
trees encoded by their vertex counts and adjacency matrices.
-/

namespace OMA.S_mo_376613

open scoped BigOperators

structure FiniteTree where
  n : ℕ
  graph : SimpleGraph (Fin n)
  isTree : graph.IsTree

/-- The specialization to `k` variables is the sum of the coloring
monomials over all proper colorings with those colors. -/
noncomputable def chromaticIn (T : FiniteTree) (k : ℕ) : MvPolynomial (Fin k) ℕ := by
  classical
  let colorings := (Finset.univ : Finset (Fin T.n → Fin k)).filter
    (fun c => ∀ u v, T.graph.Adj u v → c u ≠ c v)
  exact ∑ c ∈ colorings, ∏ v : Fin T.n, MvPolynomial.X (c v)

noncomputable def sameChromaticFunction (pair : FiniteTree × FiniteTree) : Bool := by
  classical
  exact decide (∀ k : ℕ, chromaticIn pair.1 k = chromaticIn pair.2 k)

/-- A unary vertex count terminated by a zero bit, then the row-major
adjacency matrix. The count determines where the next record begins. -/
noncomputable def encodeTree (T : FiniteTree) : List Bool := by
  classical
  exact List.replicate T.n true ++ [false] ++
    (List.finRange T.n).flatMap (fun u =>
      (List.finRange T.n).map (fun v => decide (T.graph.Adj u v)))

noncomputable def encodePair (pair : FiniteTree × FiniteTree) : List Bool :=
  encodeTree pair.1 ++ encodeTree pair.2

theorem main :
    Nonempty (Turing.TM2ComputableInPolyTime encodePair Computability.encodeBool
      sameChromaticFunction) := by
  sorry

end OMA.S_mo_376613
