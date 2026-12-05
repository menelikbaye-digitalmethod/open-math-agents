import Mathlib

/-!
# Free sequences, pseudocharacter and the cardinality of a regular space

Source: https://mathoverflow.net/questions/397945

A sequence `(x_α)_{α < κ}` in a space `X` is free if for every `β < κ` the closures of
`{x_α : α < β}` and of `{x_α : α ≥ β}` are disjoint, and `F(X)` is the supremum of the lengths of
the free sequences in `X`. Let `ψ(X)` be the pseudocharacter (the least `κ` such that every point is
the intersection of at most `κ` open sets) and `L(X)` the Lindelöf degree. Juhász proved
`|X| ≤ 2^(F(X)·ψ(X)·L(X))` for every Hausdorff space `X`, refining the Arhangel'skii-Shapirovskii
inequality `|X| ≤ 2^(t(X)·ψ(X)·L(X))`, and Juhász, Soukup and Szentmiklóssy proved
`|X| ≤ 2^(2^(F(X)·ψ(X)))` for every regular space `X`.

Question: is `|X| ≤ 2^(F(X)·ψ(X))` for every regular space `X`? `main` states this inequality for
every regular T1 space. The asker expects the answer no; a disproof is a regular T1 space `X` with
`|X| > 2^(F(X)·ψ(X))`.

Formalization: a sequence is indexed by a type `ι` with a well-order `rel`, and it is free when for
every `b : ι` the closures of the images of `{a | rel a b}` and of `{a | ¬ rel a b}` are disjoint.
A free sequence is injective, so its length is at most `|X|`, and `freeNumber X` is the supremum of
these lengths. Every initial segment of a free sequence is free, so indexing by arbitrary
well-orders gives the same supremum as indexing by initial ordinals. `pseudocharacter X` is the
supremum over `x : X` of the least size of a family of open sets with intersection `{x}`. The usual
convention of adding `ℵ₀` to cardinal functions changes nothing: an infinite Hausdorff space has an
infinite discrete subspace, and any enumeration of it in type `ω` is a free sequence. Regular T1
spaces are `T3Space`; spaces range over `Type`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_397945

def IsFreeSeq {X : Type} [TopologicalSpace X] {ι : Type} (rel : ι → ι → Prop) (f : ι → X) :
    Prop :=
  ∀ b : ι, closure (f '' {a | rel a b}) ∩ closure (f '' {a | ¬ rel a b}) = ∅

noncomputable def freeNumber (X : Type) [TopologicalSpace X] : Cardinal :=
  sSup {κ | ∃ (ι : Type) (rel : ι → ι → Prop) (f : ι → X),
    IsWellOrder ι rel ∧ IsFreeSeq rel f ∧ Cardinal.mk ι = κ}

noncomputable def pseudocharacter (X : Type) [TopologicalSpace X] : Cardinal :=
  ⨆ x : X, sInf {κ | ∃ U : Set (Set X), (∀ u ∈ U, IsOpen u) ∧ ⋂₀ U = {x} ∧ Cardinal.mk U = κ}

theorem main : ∀ (X : Type) [TopologicalSpace X] [T3Space X],
    Cardinal.mk X ≤ 2 ^ (freeNumber X * pseudocharacter X) := by
  sorry

end OMA.S_mo_397945
