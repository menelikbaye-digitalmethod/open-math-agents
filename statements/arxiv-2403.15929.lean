import Mathlib

/-!
# Does the Kromatic symmetric function distinguish all graphs?

Source: E. Pierson, *Counting induced subgraphs with the Kromatic symmetric function*,
https://arxiv.org/abs/2403.15929 (the conjecture of the abstract, v1)
Credit: @SulkBash

## The problem (as the source states it)

A *proper set colouring* of a graph `G = (V, E)` is a map `κ` assigning to every vertex a nonempty
set of colours (positive integers) such that `κ(u) ∩ κ(v) = ∅` whenever `uv ∈ E`. The
*Kromatic symmetric function* of Crew, Pechenik and Spirkl is
`X̄_G = ∑_κ ∏_{v ∈ V} ∏_{i ∈ κ(v)} x_i`,
the sum over all proper set colourings, in countably many commuting variables `x_1, x_2, …`.

**Conjecture.** `X̄_G` distinguishes all graphs: if `X̄_G = X̄_H` then `G ≅ H`.

## Formalization notes

* **Monomials.** A monomial `∏ x_i^{α_i}` is a finitely supported `α : ℕ →₀ ℕ` (colours are
  indexed by `ℕ` instead of the positive integers, which only renames the variables).
* **Coefficients.** The coefficient of `x^α` in `X̄_G` is the number of proper set colourings
  `κ : V → Finset ℕ` of weight `α`, that is, with every colour `i` used by exactly `α i` vertices
  (`ksfCoeff G α`). This number is finite, since then `κ v ⊆ α.support`. A colouring with an
  infinite colour set contributes no monomial, so colour sets are finite.
* **Equality.** `X̄_G = X̄_H` means equal coefficients for every monomial: `ksfCoeff G = ksfCoeff H`.
* **Graphs.** Finite simple graphs on arbitrary finite vertex types; `G ≅ H` is
  `Nonempty (G ≃g H)`.
-/

namespace OMA.S_arxiv_2403_15929

/-- `κ` is a proper set colouring of `G` of weight `α`: every vertex gets a nonempty colour set,
adjacent vertices get disjoint colour sets, and colour `i` is used by exactly `α i` vertices. -/
def IsProperSetColouringOfWeight {V : Type*} [Fintype V] (G : SimpleGraph V) (α : ℕ →₀ ℕ)
    (κ : V → Finset ℕ) : Prop :=
  (∀ v, (κ v).Nonempty) ∧ (∀ u v, G.Adj u v → Disjoint (κ u) (κ v)) ∧
    ∀ i, (Finset.univ.filter fun v => i ∈ κ v).card = α i

/-- The coefficient of the monomial `x^α` in the Kromatic symmetric function `X̄_G`. -/
noncomputable def ksfCoeff {V : Type*} [Fintype V] (G : SimpleGraph V) (α : ℕ →₀ ℕ) : ℕ :=
  Nat.card {κ : V → Finset ℕ // IsProperSetColouringOfWeight G α κ}

/-- Pierson's conjecture: the Kromatic symmetric function distinguishes all finite graphs. -/
theorem main :
    ∀ (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
      ksfCoeff G = ksfCoeff H → Nonempty (G ≃g H) := by
  sorry

end OMA.S_arxiv_2403_15929
