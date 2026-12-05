import Mathlib

/-!
# When is an induced subgraph of a Johnson graph Hamilton-connected?

Source: https://mathoverflow.net/questions/158635
Credit: @rynkatze (formalization written with Claude Code, model claude-opus-5-5)

The question. The Johnson graph `J(n, k)` has the `k`-subsets of `{1, ..., n}` as vertices, two being
adjacent when their intersection has size `k - 1`. A graph is Hamilton-connected if every two
vertices are joined by a Hamiltonian path; Alspach showed that Johnson graphs are Hamilton-connected.
Deleting the `k(n-k) - 2` neighbours of a vertex other than two leaves that vertex with degree two,
which destroys Hamilton-connectedness (when at least four vertices remain), so the question asks:
if `S ⊆ V(J(n, k))` with `|S| < k(n - k) - 2`, is `J(n, k) - S` always Hamilton-connected? The question
records the example `J(5, 3)`, where every deletion of three vertices leaves a Hamilton-connected
graph. The question has no answer.

Conventions.
* Vertices of `J(n, k)` are the `k`-element subsets of `Fin n`; distinct `s, t` are adjacent when
  `|s ∩ t| = k - 1`.
* `J(n, k) - S` is the subgraph induced on the vertices not in `S`.
* Hamilton-connected: every two distinct vertices are the ends of a Hamiltonian path (a walk
  visiting every vertex exactly once, Mathlib's `Walk.IsHamiltonian`).
* `k(n - k) - 2` is computed in `ℕ`; when `k(n - k) ≤ 2` the hypothesis `|S| < 0` cannot hold, which
  matches the question (no deletion is allowed then).
-/

namespace OMA.S_mo_158635

open Classical

/-- The vertices of the Johnson graph `J(n, k)`: the `k`-element subsets of `Fin n`. -/
abbrev JV (n k : ℕ) := {s : Finset (Fin n) // s.card = k}

/-- The Johnson graph `J(n, k)`. -/
def johnson (n k : ℕ) : SimpleGraph (JV n k) where
  Adj s t := s ≠ t ∧ (s.1 ∩ t.1).card = k - 1
  symm := ⟨fun s t (h : s ≠ t ∧ (s.1 ∩ t.1).card = k - 1) => ⟨h.1.symm, by rw [Finset.inter_comm]; exact h.2⟩⟩
  loopless := ⟨fun s (h : s ≠ s ∧ _) => h.1 rfl⟩

/-- A finite graph is Hamilton-connected: every two distinct vertices are joined by a Hamiltonian
path. -/
def HamiltonConnected {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ u v : V, u ≠ v → ∃ p : G.Walk u v, p.IsHamiltonian

/-- Deleting fewer than `k(n - k) - 2` vertices from `J(n, k)` leaves a Hamilton-connected graph. -/
theorem main : ∀ (n k : ℕ) (S : Finset (JV n k)), S.card < k * (n - k) - 2 →
    HamiltonConnected ((johnson n k).induce {v | v ∉ S}) := by
  sorry

end OMA.S_mo_158635
