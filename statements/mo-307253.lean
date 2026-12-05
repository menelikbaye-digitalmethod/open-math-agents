import Mathlib

/-!
# Hadwiger number of Erdős-Faber-Lovász graphs

Source: https://mathoverflow.net/questions/307253
Credit: @petepp2

A finite simple graph `G = (V, E)` is an `n`-Erdős-Faber-Lovász (EFL) graph if there are `n`
subsets `S₁, …, Sₙ` of `V` such that each `Sₖ` has `n` elements, `|Sₖ ∩ Sⱼ| ≤ 1` for `k ≠ j`,
`V = ⋃ₖ Sₖ` and `E = ⋃ₖ [Sₖ]²` (so `G` is an edge-disjoint union of `n` cliques `Kₙ`, any two
sharing at most one vertex). The Erdős-Faber-Lovász conjecture says `χ(G) ≤ n` for such `G`.
The Hadwiger number `η(G)` is the largest `t` such that `Kₜ` is a minor of `G`.

Question: is there `C ∈ ℕ` such that for all `n ∈ ℕ`, every `n`-EFL graph `G` has `η(G) ≤ C n`?

Formalization notes:
* `main` states the affirmative answer; a proof of `¬ main` answers the question no.
* A finite simple graph is `G : SimpleGraph V` with `[Fintype V]`; the sets `Sₖ` are indexed by
  `Fin n`. Every finite graph is isomorphic to one on a type in `Type`, so quantifying over
  `V : Type` loses nothing.
* `[Sₖ]²` is the set of 2-element subsets of `Sₖ`, so `E = ⋃ₖ [Sₖ]²` says: `u` and `v` are
  adjacent iff `u ≠ v` and some `Sₖ` contains both.
* `Kₜ` is a minor of `G` iff there are `t` nonempty, pairwise disjoint vertex sets (branch sets),
  each inducing a connected subgraph of `G`, with an edge of `G` between any two of them.
* `η(G) ≤ C n` is written as: every `t` such that `Kₜ` is a minor of `G` satisfies `t ≤ C n`.
  For finite `G` this is equivalent (the set of such `t` contains `0` and is bounded by `|V|`),
  and it avoids taking a maximum.
-/

namespace OMA.S_mo_307253

/-- `G` is an `n`-Erdős-Faber-Lovász graph: there are `S₁, …, Sₙ ⊆ V` with `|Sₖ| = n`,
`|Sₖ ∩ Sⱼ| ≤ 1` for `k ≠ j`, `V = ⋃ₖ Sₖ` and `E = ⋃ₖ [Sₖ]²`. -/
def IsEFL {V : Type} [DecidableEq V] (n : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ S : Fin n → Finset V,
    (∀ k, (S k).card = n) ∧
    (∀ k j, k ≠ j → (S k ∩ S j).card ≤ 1) ∧
    (∀ v : V, ∃ k, v ∈ S k) ∧
    (∀ u v : V, G.Adj u v ↔ u ≠ v ∧ ∃ k, u ∈ S k ∧ v ∈ S k)

/-- The complete graph `Kₜ` is a minor of `G`: there are `t` nonempty, pairwise disjoint branch
sets, each inducing a connected subgraph, with an edge of `G` between any two of them. -/
def HasCompleteMinor {V : Type} (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ B : Fin t → Set V,
    (∀ i, (B i).Nonempty) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    (∀ i, (G.induce (B i)).Connected) ∧
    (∀ i j, i ≠ j → ∃ u ∈ B i, ∃ v ∈ B j, G.Adj u v)

/-- MathOverflow 307253: there is `C ∈ ℕ` such that for every `n`, every `n`-EFL graph `G` has
Hadwiger number `η(G) ≤ C n`. -/
theorem main :
    ∃ C : ℕ, ∀ (n : ℕ) (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      IsEFL n G → ∀ t : ℕ, HasCompleteMinor G t → t ≤ C * n := by
  sorry

end OMA.S_mo_307253
