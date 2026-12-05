import Mathlib

/-!
# Graphs, non-Hausdorfness and Wallman compactifications of non-regular spaces

Source: https://mathoverflow.net/questions/92517
Credit: @xor2k

The question (MathOverflow 92517) reads:
  Given a non-Hausdorff space X, one can form a graph G_X: vertices the points of X, edges
  indicating point pairs not separated by open sets.  Up to graph-theoretically (but not
  topologically) isolated points, I believe one can achieve any graph as a G_X just by
  realizing edges with copies of the so-called bug-eyed line.

What is stated: the belief of the asker, that every simple graph is, up to isolated vertices,
of the form G_X: for every simple graph `H` on a type `V` there are a topological space `X` and
an injective map from `V` to `X` such that two vertices of `H` are adjacent exactly when their
images are adjacent in G_X, and every point of `X` outside the image is an isolated vertex of
G_X. The main question of the post (graph-theoretic constraints for Wallman compactifications)
asks for constraints without a candidate and is not stated.

Reading choices:
* Two distinct points are separated by open sets when they have disjoint open neighbourhoods
  (`SeparatedNhds`); G_X joins two distinct points that are not separated.
* Graph means simple graph on a vertex type in `Type`; the method (copies of the bug-eyed
  line) and the parenthetical remark that the added points need not be topologically isolated
  describe the asker's construction and are not part of the statement.
-/

namespace OMA.S_mo_92517

/-- The graph G_X of a topological space: distinct points not separated by open sets. -/
def nonSepGraph (X : Type) [TopologicalSpace X] : SimpleGraph X where
  Adj x y := x ≠ y ∧ ¬ SeparatedNhds ({x} : Set X) {y}
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun hs => h.2 hs.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Every simple graph is G_X for some space X, up to isolated vertices of G_X. -/
theorem main :
    ∀ (V : Type) (H : SimpleGraph V), ∃ (X : Type) (_ : TopologicalSpace X) (ι : V → X),
      Function.Injective ι ∧ (∀ u v, (nonSepGraph X).Adj (ι u) (ι v) ↔ H.Adj u v) ∧
      ∀ x, x ∉ Set.range ι → ∀ y, ¬ (nonSepGraph X).Adj x y := by
  sorry

end OMA.S_mo_92517
