import Mathlib

/-!
# Hippchen's conjecture on longest paths in k-connected graphs

Source: T. Hippchen, *Intersections of longest paths and cycles*, M.S. thesis, Georgia State
University, 2008 (catalogue entry `hippchen-longest-paths-conjecture`).
Credit: @sirrenderstudios

Conjecture (Hippchen): if `G` is a `k`-connected graph, then any two longest paths of `G` have at
least `k` vertices in common. The complete bipartite graph `K_{k, 2k+2}` shows this would be
tight. Proved for `k ≤ 6` and for dense ranges; open in general.

Conventions:
* A finite simple graph on `n` vertices is `G : SimpleGraph (Fin n)`; `k ≥ 1`.
* `k`-connected (vertex connectivity): `G` has more than `k` vertices and removing any set of
  fewer than `k` vertices leaves a connected graph (`G.induce Sᶜ` is connected).
* A path is a walk `p : G.Walk a b` with `p.IsPath`. It is *longest* if no path of `G` (between
  any two vertices) has greater length. Its vertex set is `p.support.toFinset`.
-/

namespace OMA.S_hippchen_longest_paths_conjecture

/-- `G` is `k`-connected: more than `k` vertices, and deleting fewer than `k` vertices leaves it
connected. -/
def IsKConnected {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  k < n ∧ ∀ S : Finset (Fin n), S.card < k → (G.induce ((S : Set (Fin n))ᶜ)).Connected

/-- `p` is a longest path of `G`. -/
def IsLongestPath {n : ℕ} (G : SimpleGraph (Fin n)) {a b : Fin n} (p : G.Walk a b) : Prop :=
  p.IsPath ∧ ∀ (x y : Fin n) (q : G.Walk x y), q.IsPath → q.length ≤ p.length

/-- Hippchen's conjecture: two longest paths of a `k`-connected graph share at least `k`
vertices. -/
theorem main :
    ∀ (n k : ℕ), 1 ≤ k → ∀ (G : SimpleGraph (Fin n)), IsKConnected G k →
      ∀ (a b c d : Fin n) (p : G.Walk a b) (q : G.Walk c d),
        IsLongestPath G p → IsLongestPath G q →
          k ≤ (p.support.toFinset ∩ q.support.toFinset).card := by
  sorry

end OMA.S_hippchen_longest_paths_conjecture
