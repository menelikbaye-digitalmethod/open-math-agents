import Mathlib

/-!
# A013999: From applying the rational mean to the number e.

Source: https://oeis.org/A013999
Credit: @jsnider3

Formalizes the conjecture of Martin Rubey (Oct 15 2023) recorded in A013999: this is also the
number of acyclic orientations of the complement of the path graph.

Conventions:
* The terms are given by the entry's formula (Emanuele Munarini, Jul 01 2013)
  a(n) = Sum_{k=0..floor((n+1)/2)} binomial(n-k+1,k)*(-1)^k*(n-k+1)!, which reproduces the listed
  terms 1, 1, 2, 8, 42, 258, 1824, ... (offset 0).
* The path graph is Mathlib's `SimpleGraph.pathGraph m` on `Fin m` (vertices i and i + 1 adjacent)
  and its complement is `(SimpleGraph.pathGraph m)ᶜ`. The index is matched as a(n) for the path on
  n + 1 vertices: on 3 vertices the complement has one edge and 2 = a(2) acyclic orientations, on
  4 vertices it is again a path with three edges and 8 = a(3) acyclic orientations (with n vertices
  instead, the count for n = 2 would be 1, not a(2) = 2). A separate program confirmed the counts
  a(n) for n = 0, ..., 8.
* An orientation of a simple graph chooses, for every edge {u, v}, exactly one of the directions
  u -> v and v -> u, and no arc joins non-adjacent vertices; it is acyclic when it has no directed
  cycle, i.e. no vertex is reachable from itself by a nonempty directed path
  (`Relation.TransGen`). Orientations are encoded as Boolean relations and counted with `Nat.card`.
-/

namespace OMA.S_oeis_a013999

/-- A013999, by Munarini's formula. -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range ((n + 1) / 2 + 1),
    ((n - k + 1).choose k : ℤ) * (-1) ^ k * ((n - k + 1).factorial : ℤ)

/-- `r` is an acyclic orientation of the simple graph `G`. -/
def IsAcyclicOrientation {V : Type} (G : SimpleGraph V) (r : V → V → Bool) : Prop :=
  (∀ u v, r u v = true → G.Adj u v) ∧
  (∀ u v, G.Adj u v → (r u v = true ∨ r v u = true)) ∧
  (∀ u v, r u v = true → r v u = false) ∧
  (∀ u, ¬ Relation.TransGen (fun x y => r x y = true) u u)

/-- The number of acyclic orientations of the complement of the path graph on `m` vertices. -/
noncomputable def acyclicOrientations (m : ℕ) : ℕ :=
  Nat.card {r : Fin m → Fin m → Bool // IsAcyclicOrientation (SimpleGraph.pathGraph m)ᶜ r}

/-- Rubey's conjecture recorded in A013999. -/
theorem main : ∀ n : ℕ, (acyclicOrientations (n + 1) : ℤ) = a n := by
  sorry

end OMA.S_oeis_a013999
