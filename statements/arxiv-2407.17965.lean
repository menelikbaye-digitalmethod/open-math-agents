import Mathlib

/-!
# Convex hulls in finite posets keep a unique maximal / minimal element

Source: https://arxiv.org/abs/2407.17965 (Erlend D. Børve, Jacob Fjeld Grevstad, Endre S. Rundsveen,
*τ-tilting finiteness and g-tameness: Incidence algebras of posets and concealed algebras*,
Lemma 4.24, item (1), first sentence; the definition of convex hull is the sentence before it)

> If $P$ is a poset and $P'\subseteq P$ is a subposet, one defines the convex hull $P'$ in $P$ as
> the smallest convex subposet of $P$ containing $P'$. It is denoted $\overline{P'}$.
>
> Let $P$ be a finite poset. Let $P'$ be a subposet of $P$. If $P'$ has a unique maximal or a
> unique minimal element, so does its convex hull $\overline{P'}$ in $P$.

What is stated: the first sentence of item (1) of the lemma, for both readings at once: if `S`
has a unique maximal element then so does its convex hull, and if `S` has a unique minimal
element then so does its convex hull. The second sentence of item (1) (simple connectedness)
and the other items of the lemma are not stated here.

Conventions: `P` is a finite partial order (`Fintype P`, `PartialOrder P`); a subposet is a
subset `S : Set P` with the induced order. A subset `T` is convex in `P` when `x, y ∈ T` and
`x ≤ z ≤ y` imply `z ∈ T`, which is Mathlib's `Set.OrdConnected T`. The convex hull `hull S` is
the smallest convex subset containing `S`, defined as the intersection of all convex subsets
containing `S`. `m` is a maximal element of a subset `T` when `Maximal (· ∈ T) m` (i.e. `m ∈ T`
and no element of `T` is strictly above `m`), and dually `Minimal (· ∈ T) m`; "unique" is `∃!`.
-/

namespace OMA.S_arxiv_2407_17965

/-- The convex hull of `S` in `P`: the intersection of all order-convex subsets containing `S`. -/
def hull {P : Type*} [PartialOrder P] (S : Set P) : Set P :=
  ⋂₀ {T : Set P | S ⊆ T ∧ T.OrdConnected}

theorem main : ∀ (P : Type) [Fintype P] [PartialOrder P] (S : Set P),
    ((∃! m, Maximal (· ∈ S) m) → ∃! m, Maximal (· ∈ hull S) m) ∧
    ((∃! m, Minimal (· ∈ S) m) → ∃! m, Minimal (· ∈ hull S) m) := by
  sorry

end OMA.S_arxiv_2407_17965
