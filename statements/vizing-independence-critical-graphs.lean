import Mathlib

/-!
# Vizing's independence number conjecture for edge-chromatic critical graphs

Source: V. G. Vizing, *Some unsolved problems in graph theory*, Uspekhi Mat. Nauk 23 (1968)
(catalogue entry `vizing-independence-critical-graphs`).
Credit: @sirrenderstudios

A graph `G` with maximum degree `Δ` is `Δ`-critical if it is connected, has chromatic index
`Δ + 1` (class 2), and `G − e` is `Δ`-edge-colourable for every edge `e`.

Conjecture (Vizing): every `Δ`-critical graph on `n` vertices has independence number at most
`n / 2`.

Conventions:
* A finite simple graph on `n` vertices is `G : SimpleGraph (Fin n)`; `Δ = G.maxDegree`.
* A proper `k`-edge-colouring of `G` is a map `c : G.edgeSet → Fin k` giving distinct colours to
  distinct edges that share an endpoint. By Vizing's theorem the chromatic index is `Δ` or
  `Δ + 1`, so "chromatic index `Δ + 1`" is stated as "not `Δ`-edge-colourable".
* `G − e` is `G.deleteEdges {e}`; it is required to be `Δ`-edge-colourable with `Δ` the maximum
  degree of `G`.
* Independence number at most `n / 2` is stated as `2 * S.card ≤ n` for every independent set
  `S`.
-/

namespace OMA.S_vizing_independence_critical_graphs

/-- `G` has a proper edge colouring with `k` colours. -/
def IsEdgeColorable {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  ∃ c : G.edgeSet → Fin k, ∀ e₁ e₂ : G.edgeSet, e₁ ≠ e₂ →
    (∃ v : Fin n, v ∈ (e₁ : Sym2 (Fin n)) ∧ v ∈ (e₂ : Sym2 (Fin n))) → c e₁ ≠ c e₂

open Classical in
/-- `G` is `Δ`-critical with `Δ` its maximum degree: connected, class 2, and every edge-deleted
subgraph is `Δ`-edge-colourable. -/
def IsCritical {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  G.Connected ∧ ¬ IsEdgeColorable G G.maxDegree ∧
    ∀ e ∈ G.edgeSet, IsEdgeColorable (G.deleteEdges {e}) G.maxDegree

/-- Vizing's conjecture: every independent set of a `Δ`-critical graph on `n` vertices has at
most `n / 2` vertices. -/
theorem main :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsCritical G →
      ∀ S : Finset (Fin n), (∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) → 2 * S.card ≤ n := by
  sorry

end OMA.S_vizing_independence_critical_graphs
