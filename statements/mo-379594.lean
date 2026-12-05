import Mathlib

/-!
# Characterization of Menger property using Menger game

Source: https://mathoverflow.net/questions/379594
Credit: @pankajarm

What is stated: the question `Does there exist a family A (closed under arbitrary unions) of
subsets of a space X for which Player ONE has a winning strategy in the game G_fin(A, A) and X
satisfies S_fin(A, A)?`, answered YES: there are a set `X` and a family `A` of subsets of `X`
such that (1) `A` is closed under arbitrary unions, (2) ONE has a winning strategy in the Menger
game played with covers of `X` by members of `A` (`OneWins A`), and (3) `X` satisfies the
selection principle S_fin for covers by members of `A` (`SFin A`). So the Hurewicz theorem quoted
in the post fails once closure under finite intersections is dropped.
Reading choices: as in the post, where the family of open sets is replaced by `A`, the class of
covers in `G_fin` and `S_fin` is the class of all covers of `X` by members of `A`
(`IsCover A U`: `U ⊆ A` and the union of `U` is `X`). `SFin A`: for every sequence `U 0, U 1, ...`
of such covers there are finite `V n ⊆ U n` whose union `⋃ n, V n` is again a cover of `X`.
The game: in inning `n` ONE plays a cover `U n` by members of `A`, TWO answers with a finite
`V n ⊆ U n`; TWO wins iff the sets chosen in all innings cover `X`. A strategy for ONE is a map
`σ` from the list of the previous moves of TWO to a cover; it is winning if every play
`V 0, V 1, ...` of TWO that is legal against it (`V n` finite and contained in
`σ [V 0, ..., V (n-1)]`) fails to cover `X`. Only the underlying set of the space matters, so `X`
is a type; the example in the proof file lives on the Baire space `ℕ → ℕ` and its members are
open sets there. Since (1) gives closure under unions (in particular the empty set is in `A`),
the Hurewicz theorem shows that such an `A` cannot be closed under finite intersections, so that
clause of the post is automatic and is not repeated in the statement.
Asks left out: none (the informal `What happens if ...` is made precise by the final question).
How it is settled: proved in the proof file with `X = ℕ → ℕ` and `A` the unions of the sets
`B(y, n, k) = {x : x does not extend y|n, or x n < k}`; ONE plays the covers
`{B(y, n, k) : k}` along the branch `y` dictated by the answers of TWO.
-/

namespace OMA.S_mo_379594

/-- `U` is a cover of `X` by members of `A`. -/
def IsCover {X : Type} (A : Set (Set X)) (U : Set (Set X)) : Prop :=
  U ⊆ A ∧ ⋃₀ U = Set.univ

/-- The selection principle `S_fin` for the covers of `X` by members of `A`. -/
def SFin {X : Type} (A : Set (Set X)) : Prop :=
  ∀ U : ℕ → Set (Set X), (∀ n, IsCover A (U n)) →
    ∃ V : ℕ → Set (Set X), (∀ n, V n ⊆ U n ∧ (V n).Finite) ∧ ⋃₀ (⋃ n, V n) = Set.univ

/-- Player ONE has a winning strategy in the game `G_fin` for the covers of `X` by members
of `A`. -/
def OneWins {X : Type} (A : Set (Set X)) : Prop :=
  ∃ σ : List (Set (Set X)) → Set (Set X), (∀ l, IsCover A (σ l)) ∧
    ∀ V : ℕ → Set (Set X), (∀ n, V n ⊆ σ ((List.range n).map V) ∧ (V n).Finite) →
      ⋃₀ (⋃ n, V n) ≠ Set.univ

theorem main : ∃ (X : Type) (A : Set (Set X)),
    (∀ S : Set (Set X), S ⊆ A → ⋃₀ S ∈ A) ∧ OneWins A ∧ SFin A := by sorry

end OMA.S_mo_379594
