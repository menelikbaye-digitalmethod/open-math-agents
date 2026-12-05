import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Order.Basic

namespace OMA.S_arxiv_1904_04628

/-- The part of a nonordering tree below the root edge. The path is stored
with its most recent label first. Each leaf gives a nonempty product of
labels already on the path, in any order and with repetitions allowed. -/
inductive NonorderingSubtree {S G : Type*} [Group G] (eval : FreeGroup S →* G) :
    List (FreeGroup S) → Prop
  | leaf {path : List (FreeGroup S)} (word : List (FreeGroup S))
      (nonempty : word ≠ []) (onPath : ∀ w ∈ word, w ∈ path)
      (relation : eval word.prod = 1) : NonorderingSubtree eval path
  | branch {path : List (FreeGroup S)} (w : FreeGroup S) (nontrivial : eval w ≠ 1)
      (left : NonorderingSubtree eval (w :: path))
      (right : NonorderingSubtree eval (w⁻¹ :: path)) : NonorderingSubtree eval path

def IsLeftOrderable (G : Type*) [Group G] : Prop :=
  ∃ order : LinearOrder G, letI := order
  ∀ (a : G) {b c : G}, b < c → a * b < a * c

/-- Dunfield, arXiv:1904.04628v2, Theorem 5.4. The defining map evaluates
words in the chosen generators. The implication holds for any evaluation map. -/
theorem main : ∀ {S G : Type*} [Group G] (eval : FreeGroup S →* G),
    (∃ w, eval w ≠ 1 ∧ NonorderingSubtree eval [w]) → ¬ IsLeftOrderable G := by
  sorry

end OMA.S_arxiv_1904_04628
