import Mathlib

/-!
# abundance of "full" couples

Source: https://mathoverflow.net/questions/290906 (jcdornano, 17 January 2018)
Credit: @sobrien032

Question (MathOverflow 290906, jcdornano, 17 January 2018). Let `G` be a finite set, and let
`A ⊆ P(G)`. Denote by `max(A)` the set of maximal elements of `A` for inclusion. For `Y ∈ A`,
denote `A_Y = {X ∈ A | X ⊂ Y}`. Say `a ∈ G` is *full* in `Y ∈ A` and write `F_A(a, Y)` if
`a ∈ ⋂ max(A_Y)`, and define `F_A(a, .) := {Y ∈ A | F_A(a, Y)}`.
"Does there exists a constant `C < 1` such that for any finite set `G` and any `A ⊂ P(G)` there
exists `a ∈ G`, such that `|F_A(a, .)| / |A| ≤ C`?"

`main` states the affirmative answer.

Definitions and conventions:
* A finite set `G` is modeled as a finite type `(G : Type) [Fintype G]` (quantifying over `Type`
  covers all finite sets up to bijection). A subset `A` of `P(G)` is modeled as
  `A : Finset (Finset G)`.
* `[Nonempty G]` is required because the conclusion asks for an element `a ∈ G`, and `A.Nonempty`
  is required so that the ratio `|F_A(a, .)| / |A|` is a genuine real quotient rather than `0 / 0`.
* `maxSets A` is `{X ∈ A | ∀ Z ∈ A, ¬ (X ⊂ Z)}`, the inclusion-maximal elements of `A`.
* `lowerFamily A Y` is `{X ∈ A | X ⊂ Y}`, the family `A_Y` of strict subsets of `Y` in `A`.
* `IsFull A a Y` formalizes `F_A(a, Y)`, i.e. `a ∈ ⋂ max(A_Y)`, with the empty intersection
  taken to be empty: `(maxSets (lowerFamily A Y)).Nonempty ∧ ∀ X ∈ maxSets (lowerFamily A Y), a ∈ X`.
  This matches the question's down-set example (where `F_{A_2}(x, .)` is empty for every `x`,
  including at `Y = ∅` where `A_∅ = ∅`), rules out trivial one-set counterexamples such as
  `A = {∅}` or `A = {G}` that arise under the vacuous-intersection conventions `⋂ ∅ = G` or
  `⋂ ∅ = Y`, and makes `main` weaker (so a disproof under this convention implies a disproof under
  the vacuous-intersection conventions as well).
* `fullSet A a` is `{Y ∈ A | IsFull A a Y}`, corresponding to `F_A(a, .)`.
* Cardinalities are cast to `ℝ` before dividing; `C : ℝ` satisfies `C < 1`.
* What was not stated: the two illustrative examples (the chain `A_1` and a finite down-set `A_2`)
  and the separate conditional remark relating intersection-closed families `A'` to Frankl's
  union-closed sets conjecture are background context rather than part of the question, and are
  not stated.
-/

namespace OMA.S_mo_290906

open Classical in
/-- The set of inclusion-maximal elements of a family `A` of finite subsets of `G`. -/
noncomputable def maxSets {G : Type*} (A : Finset (Finset G)) : Finset (Finset G) :=
  A.filter fun X => ∀ Z ∈ A, ¬ (X ⊂ Z)

open Classical in
/-- The family `A_Y = {X ∈ A | X ⊂ Y}` of strict subsets of `Y` belonging to `A`. -/
noncomputable def lowerFamily {G : Type*} (A : Finset (Finset G)) (Y : Finset G) :
    Finset (Finset G) :=
  A.filter fun X => X ⊂ Y

/-- `a : G` is full in `Y` with respect to `A` (`F_A(a, Y)`) if `max(A_Y)` is nonempty and `a`
belongs to every set in `max(A_Y)`. -/
def IsFull {G : Type*} (A : Finset (Finset G)) (a : G) (Y : Finset G) : Prop :=
  (maxSets (lowerFamily A Y)).Nonempty ∧ ∀ X ∈ maxSets (lowerFamily A Y), a ∈ X

open Classical in
/-- The set `F_A(a, .) = {Y ∈ A | F_A(a, Y)}` of sets in `A` in which `a` is full. -/
noncomputable def fullSet {G : Type*} (A : Finset (Finset G)) (a : G) : Finset (Finset G) :=
  A.filter fun Y => IsFull A a Y

/-- There exists a constant `C < 1` such that for every finite nonempty set `G` and every nonempty
family `A ⊆ P(G)`, some `a ∈ G` satisfies `|F_A(a, .)| / |A| ≤ C`. -/
theorem main :
    ∃ C : ℝ, C < 1 ∧
      ∀ (G : Type) [Fintype G] [Nonempty G] (A : Finset (Finset G)), A.Nonempty →
        ∃ a : G, ((fullSet A a).card : ℝ) / (A.card : ℝ) ≤ C := by
  sorry

end OMA.S_mo_290906
