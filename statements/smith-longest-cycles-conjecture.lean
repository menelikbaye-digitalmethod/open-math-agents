import Mathlib

/-!
# Smith's conjecture on longest cycles in k-connected graphs

Source: S. Smith; recorded by M. Grötschel, *On intersections of longest cycles*, in Graph Theory
and Combinatorics, Academic Press 1984 (catalogue entry `smith-longest-cycles-conjecture`).
Credit: @sirrenderstudios

Conjecture (Smith): for every `k ≥ 2`, any two longest cycles of a `k`-connected graph have at
least `k` vertices in common. The complete bipartite graph `K_{k, n−k}` (`n ≥ 3k`) shows the bound
is sharp.

Conventions:
* A finite simple graph on `n` vertices is `G : SimpleGraph (Fin n)`.
* `k`-connected (vertex connectivity): `G` has more than `k` vertices and removing any set of
  fewer than `k` vertices leaves a connected graph (`G.induce Sᶜ` is connected).
* A cycle is a closed walk `c : G.Walk u u` with `c.IsCycle`. It is *longest* if no cycle of `G`
  (at any base vertex) has greater length. Its vertex set is `c.support.toFinset`.
-/

namespace OMA.S_smith_longest_cycles_conjecture

/-- `G` is `k`-connected: more than `k` vertices, and deleting fewer than `k` vertices leaves it
connected. -/
def IsKConnected {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  k < n ∧ ∀ S : Finset (Fin n), S.card < k → (G.induce ((S : Set (Fin n))ᶜ)).Connected

/-- `c` is a longest cycle of `G`. -/
def IsLongestCycle {n : ℕ} (G : SimpleGraph (Fin n)) {u : Fin n} (c : G.Walk u u) : Prop :=
  c.IsCycle ∧ ∀ (w : Fin n) (d : G.Walk w w), d.IsCycle → d.length ≤ c.length

/-- Smith's conjecture: for `k ≥ 2`, two longest cycles of a `k`-connected graph share at least
`k` vertices. -/
theorem main :
    ∀ (n k : ℕ), 2 ≤ k → ∀ (G : SimpleGraph (Fin n)), IsKConnected G k →
      ∀ (u v : Fin n) (c : G.Walk u u) (d : G.Walk v v),
        IsLongestCycle G c → IsLongestCycle G d →
          k ≤ (c.support.toFinset ∩ d.support.toFinset).card := by
  sorry

end OMA.S_smith_longest_cycles_conjecture
