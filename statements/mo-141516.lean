import Mathlib

/-!
# Bits needed for the odd/even difference of edge-induced subgraphs

Source: https://mathoverflow.net/questions/141516
-- Credit: @max-otc

Let H = (V, E) be a k-uniform connected hypergraph with n = |V| and m = |E|. Let O_w (resp.
E_w) be the number of edge-induced subgraphs of H with w vertices and an odd (resp. even)
number of hyperedges. Let Δ_w = O_w - E_w, let b_w be the number of bits required to encode
Δ_w, and let b = max_w b_w. The asker expects that b ∈ o(m).

The statement below is this expectation. The source also asks for the best upper bound
f(n, m, k) on b. That is an open-ended request rather than a precise claim, so it is not
formalized. The expectation is the asker's guess, and the statement records it as asserted,
without claiming that it is true.

Conventions:
* The vertex set is `Fin n`. The hyperedges form a finite set `E` of subsets of `Fin n`,
  each of size `k`.
* Connected means that any two vertices are joined by a chain of vertices in which
  consecutive vertices lie in a common hyperedge.
* An edge-induced subgraph is given by a set `F ⊆ E` of hyperedges. Its vertex set is the
  union of the members of `F`. The empty set `F` is counted (with w = 0).
* b_w is the binary length `Nat.size` of |Δ_w|. A sign bit would change b by at most 1,
  which does not affect whether b ∈ o(m).
* The maximum is over 0 ≤ w ≤ n.
* b ∈ o(m) is read as follows: for each fixed k, and for every ε > 0, we have b ≤ ε m for
  all connected k-uniform hypergraphs with sufficiently many hyperedges m. This holds
  uniformly in n and in the hypergraph.
-/

namespace OMA.S_mo_141516

/-- The sets of hyperedges `F ⊆ E` whose edge-induced subgraph has exactly `w` vertices. -/
def subgraphs {n : ℕ} (E : Finset (Finset (Fin n))) (w : ℕ) :
    Finset (Finset (Finset (Fin n))) :=
  E.powerset.filter (fun F => (F.biUnion id).card = w)

/-- O_w: the number of edge-induced subgraphs with `w` vertices and an odd number of
hyperedges. -/
def oddCount {n : ℕ} (E : Finset (Finset (Fin n))) (w : ℕ) : ℕ :=
  ((subgraphs E w).filter (fun F => F.card % 2 = 1)).card

/-- E_w: the number of edge-induced subgraphs with `w` vertices and an even number of
hyperedges. -/
def evenCount {n : ℕ} (E : Finset (Finset (Fin n))) (w : ℕ) : ℕ :=
  ((subgraphs E w).filter (fun F => F.card % 2 = 0)).card

/-- Δ_w = O_w - E_w. -/
def delta {n : ℕ} (E : Finset (Finset (Fin n))) (w : ℕ) : ℤ :=
  (oddCount E w : ℤ) - (evenCount E w : ℤ)

/-- b = max_w b_w, where b_w is the binary length of |Δ_w|. -/
def bits {n : ℕ} (E : Finset (Finset (Fin n))) : ℕ :=
  (Finset.range (n + 1)).sup (fun w => Nat.size (delta E w).natAbs)

/-- Connectivity of the hypergraph on the vertex set `Fin n` with hyperedge set `E`. -/
def IsConnectedHypergraph {n : ℕ} (E : Finset (Finset (Fin n))) : Prop :=
  ∀ u v : Fin n, Relation.ReflTransGen (fun x y => ∃ e ∈ E, x ∈ e ∧ y ∈ e) u v

theorem main :
    ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ (n : ℕ) (E : Finset (Finset (Fin n))),
      (∀ e ∈ E, e.card = k) → IsConnectedHypergraph E → M ≤ E.card →
        (bits E : ℝ) ≤ ε * (E.card : ℝ) := by
  sorry

end OMA.S_mo_141516
