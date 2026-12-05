import OMAStatements.S_opg_caccetta_haggkvist_conjecture

/-!
# Caccetta–Häggkvist: split off semicomplete digraphs

H1 is the case where every two distinct vertices are joined by an arc in at least one direction
(semicomplete digraphs, including all tournaments). There a pair of opposite arcs is a `2`-cycle;
otherwise the digraph is a tournament, so arc counting gives `2r < n`, i.e. `⌈n/r⌉ ≥ 3`, and the
shortest directed cycle (which exists since every outdegree is positive) has length at most `3`:
a longer cycle `v₀ → v₁ → v₂ → ⋯` either has the chord `v₀ → v₂` (a shorter cycle) or the arc
`v₂ → v₀` (a directed triangle).
H2 is the remaining case: some pair of distinct vertices is joined by no arc.
-/

-- Credit: @dogaozden

namespace OMA.R_opg_caccetta_haggkvist_conjecture_R3

open OMA.S_opg_caccetta_haggkvist_conjecture

/-- Semicomplete digraphs: every two distinct vertices are joined by an arc. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj] (r : ℕ),
    1 ≤ r → (∀ v, ¬ G.Adj v v) → (∀ v, r ≤ outdegree G v) →
    (∀ u v : V, u ≠ v → G.Adj u v ∨ G.Adj v u) →
    ∃ k, k ≤ ⌈(Fintype.card V : ℚ) / r⌉₊ ∧ HasDirectedCycleOfLength G k

/-- The rest: some pair of distinct vertices is joined by no arc. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj] (r : ℕ),
    1 ≤ r → (∀ v, ¬ G.Adj v v) → (∀ v, r ≤ outdegree G v) →
    ¬ (∀ u v : V, u ≠ v → G.Adj u v ∨ G.Adj v u) →
    ∃ k, k ≤ ⌈(Fintype.card V : ℚ) / r⌉₊ ∧ HasDirectedCycleOfLength G k

theorem main : H1 → H2 → type_of% @OMA.S_opg_caccetta_haggkvist_conjecture.main := by
  intro h1 h2 V _ _ G _ r hr hl hd
  by_cases h : ∀ u v : V, u ≠ v → G.Adj u v ∨ G.Adj v u
  · exact h1 V G r hr hl hd h
  · exact h2 V G r hr hl hd h

end OMA.R_opg_caccetta_haggkvist_conjecture_R3
