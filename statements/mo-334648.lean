import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Sym.Sym2

/-!
# Strong chromatic index of prismatic cubic graphs

Source: https://mathoverflow.net/questions/334648 (2019).

A strong edge `k`-colouring of a cubic graph is a colouring of its edges with `k` colours in
which any two distinct edges that share a vertex, or are both incident to a common third edge,
get different colours. The strong chromatic index `χ_S(G)` is the least such `k`.

An `n`-prismatic graph is a cubic graph obtained by joining two disjoint circuits of order `n`
with a perfect matching. Question 1 (the main question) asks:

> Let `G` be prismatic of girth at least 4. Is the strong chromatic index of `G` at most 8?
> Moreover, if the girth of `G` is greater than 4, then, is the strong chromatic index of `G`
> at most 7?

This file states the first sentence. Up to isomorphism, an `n`-prismatic graph has vertex set
`Fin n ⊕ Fin n`, the circuits `inl 0, inl 1, …, inl (n-1)` and `inr 0, …, inr (n-1)` (in
this cyclic order), and the matching `inl i — inr (σ i)` for a permutation `σ` of `Fin n`.
A simple graph has girth at least 4 exactly when it has no triangle (`CliqueFree 3`).
-/

namespace OMA.S_mo_334648

/-- `i` and `j` are consecutive on the circuit `0, 1, …, n-1` of length `n`. -/
def CycAdj (n : ℕ) (i j : Fin n) : Prop := (i.val + 1) % n = j.val ∨ (j.val + 1) % n = i.val

/-- The `n`-prismatic graph with matching `σ`: two circuits of order `n` on `inl _` and
`inr _`, joined by the perfect matching `inl i — inr (σ i)`. -/
def prism (n : ℕ) (σ : Equiv.Perm (Fin n)) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj
    | Sum.inl i, Sum.inl j => i ≠ j ∧ CycAdj n i j
    | Sum.inr i, Sum.inr j => i ≠ j ∧ CycAdj n i j
    | Sum.inl i, Sum.inr j => σ i = j
    | Sum.inr i, Sum.inl j => σ j = i
  symm := ⟨by
    rintro (i | i) (j | j) h
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    rintro (i | i) h
    · exact h.1 rfl
    · exact h.1 rfl⟩

/-- Two edges touch: they share a vertex. -/
def Touch {V : Type*} (e f : Sym2 V) : Prop := ∃ v, v ∈ e ∧ v ∈ f

/-- `c` is a strong edge colouring of `G`: distinct edges that share a vertex, or that both
touch a common edge, get different colours. -/
def IsStrongEdgeColoring {V : Type*} (G : SimpleGraph V) {k : ℕ} (c : Sym2 V → Fin k) : Prop :=
  ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, e ≠ f →
    (Touch e f ∨ ∃ g ∈ G.edgeSet, Touch e g ∧ Touch g f) → c e ≠ c f

/-- Question 1, first part: every prismatic graph of girth at least 4 has a strong edge
8-colouring, i.e. strong chromatic index at most 8. -/
theorem main :
    ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)), 3 ≤ n → (prism n σ).CliqueFree 3 →
      ∃ c : Sym2 (Fin n ⊕ Fin n) → Fin 8, IsStrongEdgeColoring (prism n σ) c := by
  sorry

end OMA.S_mo_334648
