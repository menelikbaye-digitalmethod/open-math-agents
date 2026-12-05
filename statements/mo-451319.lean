import Mathlib

/-!
# Weaker condition for the excision axiom

Source: https://mathoverflow.net/questions/451319
Credit: @xor2k

The question (MathOverflow 451319) reads, after a first sentence that links the same question on
Mathematics Stack Exchange:
  The excision axiom in homology states that if $\overline Z\subseteq\operatorname{Int}A$, then
  $h_n(X\setminus Z,A\setminus Z)$ is isomorphic to $h_n(X,A)$, where the map is induced by the
  inclusion.
  What I want to ask is the following. Suppose I can prove the isomorphism for the special case
  that $Z$ is closed with $Z\subseteq A$ (or $Z\subseteq\operatorname{Int}A$, whichever works),
  would it imply the excision axiom
(the text ends there, without a question mark).

What is stated: the answer YES. If, for all pairs `(X, A)` and all CLOSED `Z` with
`Z ⊆ interior A`, the inclusion of `(X \ Z, A \ Z)` in `(X, A)` induces an isomorphism, then it
does so for all pairs `(X, A)` and all `Z` with `closure Z ⊆ interior A`.

Setting. Mathlib has neither a category of pairs of spaces nor homology theories given by
axioms, so the setting is built here, and it uses functoriality only:
* `h X A` is the value of the theory on the pair `(X, A)`: `X` a topological space, `A` any subset
  of `X`. It stands for `h_n (X, A)` with ONE fixed `n`. The theorem applied to every `n` gives
  the claim of the post; it is stronger, since the special case is used only in the degree `n`
  in which the conclusion is drawn.
* `PairFunctor h` is the functoriality: a map `h X A → h Y B` for every continuous `f : X → Y`
  with `f(A) ⊆ B`, compatible with identities and composition. Nothing else is assumed: no long
  exact sequence, no homotopy invariance, no dimension or additivity condition, and no group
  structure. So the theorem holds for every (covariant) functor on pairs, in particular for
  every homology theory, which makes it more general than the claim of the post.
* The values are plain types and `isomorphic, where the map is induced by the inclusion` is read
  as: the induced map is bijective. For a theory with values in abelian groups (or modules) the
  induced maps are homomorphisms, and a homomorphism is an isomorphism exactly when it is
  bijective, so nothing is lost.
* The pair `(X \ Z, A \ Z)` is the subtype of the complement `Zᶜ` with the subspace topology,
  together with its subset `Subtype.val ⁻¹' A` (the points of `X \ Z` that lie in `A`); the
  inclusion is `Subtype.val`. `interior` and `closure` are taken in `X`.

Reading choices.
* Of the two special cases the post offers, the one with `Z ⊆ interior A` is used as hypothesis.
  It is the weaker hypothesis (every closed `Z ⊆ interior A` is a closed `Z ⊆ A`), so the
  theorem also answers the variant with `Z ⊆ A`. (That variant asks for more than singular
  homology gives: for `X = [0, 1]`, `A = Z = {0}` the map from `H_0` of `((0, 1], ∅)` to `H_0` of
  `([0, 1], {0})` goes from the integers to the zero group.)
* The special case is assumed for ALL pairs `(X, A)`, as an axiom of the theory, not for one
  fixed pair: the proof applies it to the pair `(X \ Z, A \ Z)` as well.
* The theory is defined on all pairs of topological spaces (of one universe `u`) and all
  continuous maps of pairs. A theory defined only on a smaller class of pairs is covered only if
  that class contains `(X \ Z, A \ Z)` and `(X \ closure Z, A \ closure Z)` along with `(X, A)`;
  this restriction is not formalized.

The page had no answer in the public data dump of April 2024; later answers and edits were not
seen.
-/

namespace OMA.S_mo_451319

universe u v

/-- Functoriality of a family `h X A` (read: `h_n (X, A)` for one fixed `n`) on pairs `(X, A)` of
a topological space `X` and a subset `A` of `X`. -/
structure PairFunctor (h : (X : Type u) → [TopologicalSpace X] → Set X → Type v) where
  /-- The map `h X A → h Y B` induced by a continuous map `f : X → Y` with `f(A) ⊆ B`. -/
  map : ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y}
    (f : X → Y), Continuous f → Set.MapsTo f A B → h X A → h Y B
  /-- The identity map of a pair induces the identity. -/
  map_id : ∀ {X : Type u} [TopologicalSpace X] (A : Set X) (a : h X A),
    map id continuous_id (Set.mapsTo_id A) a = a
  /-- The composite of two maps of pairs induces the composite of the induced maps. -/
  map_comp : ∀ {X Y W : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
    {A : Set X} {B : Set Y} {C : Set W} (f : X → Y) (g : Y → W) (hf : Continuous f)
    (hg : Continuous g) (hfA : Set.MapsTo f A B) (hgB : Set.MapsTo g B C) (a : h X A),
    map (g ∘ f) (hg.comp hf) (hgB.comp hfA) a = map g hg hgB (map f hf hfA a)

/-- `Z` can be excised from the pair `(X, A)`: the inclusion of `(X \ Z, A \ Z)` in `(X, A)`
induces a bijection from `h (X \ Z) (A \ Z)` to `h X A`. -/
def Excises {h : (X : Type u) → [TopologicalSpace X] → Set X → Type v} (F : PairFunctor h)
    {X : Type u} [TopologicalSpace X] (A Z : Set X) : Prop :=
  Function.Bijective
    (F.map (A := Subtype.val ⁻¹' A) (B := A) (Subtype.val : ↥Zᶜ → X) continuous_subtype_val
      (fun _ hx => hx))

/-- If every closed `Z ⊆ interior A` can be excised from every pair `(X, A)`, then every `Z` with
`closure Z ⊆ interior A` can be excised from every pair `(X, A)`. -/
theorem main : ∀ (h : (X : Type u) → [TopologicalSpace X] → Set X → Type v) (F : PairFunctor h),
    (∀ (X : Type u) [TopologicalSpace X] (A Z : Set X),
      IsClosed Z → Z ⊆ interior A → Excises F A Z) →
    ∀ (X : Type u) [TopologicalSpace X] (A Z : Set X),
      closure Z ⊆ interior A → Excises F A Z := by
  sorry

end OMA.S_mo_451319
