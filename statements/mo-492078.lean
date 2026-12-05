import Mathlib

/-!
# Is every perfectly normal separable space hereditarily separable?

Source: https://mathoverflow.net/questions/492078
Credit: @rochefall
Formalization: AI-generated with Claude Code (model claude-fable-5-2), submitted by @rochefall.

The source recalls a question of Rudin and Zenor (Houston J. Math. 2 (1976), 129-134): is it
consistent that every perfectly normal separable space is hereditarily separable? It notes that
the title statement has consistent negative answers (under CH, and under MA + not CH), and that
Rudin and Zenor proved in ZFC that every perfectly normal separable manifold is hereditarily
separable. It then closes with an explicit question the author cannot answer:

  Let `X` be a locally compact locally connected perfectly normal separable space.
  Is then `X` hereditarily separable?

The consistency question itself is a statement about models of set theory and is not expressible
as a Lean proposition about topological spaces. `main` formalizes the explicit closing question,
answered affirmatively: every such space is hereditarily separable. A disproof exhibits a locally
compact, locally connected, perfectly normal, separable space with a non-separable subspace.

Formalization notes:
- Perfectly normal is read with the usual convention of set-theoretic topology that spaces are
  T1, i.e. Mathlib's `T6Space` (T0 and `PerfectlyNormalSpace`: normal, and every closed set is a
  G-delta). In particular `X` is Hausdorff, so `LocallyCompactSpace` (every point has a
  neighbourhood basis of compact sets) agrees with the other usual definitions of local
  compactness.
- Hereditarily separable means that every subspace is separable in its subspace topology:
  `SeparableSpace s` for every `s : Set X`. This is not Mathlib's `TopologicalSpace.IsSeparable s`,
  which only asks that `s` lie in the closure of a countable subset of `X` and holds for every
  subset of a separable space.
- The statement is universe polymorphic in `X`.
- The source's own remarks show that the statement without the two local hypotheses is refuted in
  some models of ZFC, so this statement might also be independent of the axioms of Lean; the
  source does not say whether its examples can be made locally compact and locally connected.
-/

namespace OMA.S_mo_492078

theorem main : ∀ (X : Type*) [TopologicalSpace X] [T6Space X] [LocallyCompactSpace X]
    [LocallyConnectedSpace X] [TopologicalSpace.SeparableSpace X],
    ∀ s : Set X, TopologicalSpace.SeparableSpace s := by
  sorry

end OMA.S_mo_492078
