import Mathlib

/-!
# the choosing of an independent set in a specific k-partite graph

Source: https://mathoverflow.net/questions/198811
Credit: @JeremyDevs

Question (MathOverflow 198811, 2015). Let `k ≥ 2` be an integer and let `G = (V, E)` be a
`k`-partite graph with classes `V_1, ..., V_k` (vertices in the same class are not adjacent)
such that (1) `Δ(G) = 2`; (2) `|V_i| = 3` for all `i`; (3) for any `i ≠ j` there do not exist
`u ∈ V_i` and `v, w ∈ V_j` such that `u` is adjacent with both `v` and `w`. Can one choose
`v_i ∈ V_i` for `i = 1, ..., k` such that `{v_1, ..., v_k}` is an independent set in `G`?

`main` states the affirmative answer.

Conventions:
* The partition is given by a class map `f : V → Fin k`; `k`-partite means adjacent vertices have
  different classes; `|V_i| = 3` is the card of the fibre of `f` over `i`.
* `Δ(G) = 2` is `G.maxDegree = 2`.
* Condition (3) (the source has the typo "adjacent with both `u` and `w`") says that two
  distinct neighbours of a vertex `u` lie in different classes.
* The choice is a map `c : Fin k → V` with `f (c i) = i` and no two chosen vertices adjacent.
-/

namespace OMA.S_mo_198811

/-- A `k`-partite graph with classes of size `3`, maximum degree `2`, and no vertex with two
neighbours in the same class has an independent transversal. -/
theorem main : ∀ (k : ℕ) (hk : 2 ≤ k) (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → Fin k),
    (∀ u v, G.Adj u v → f u ≠ f v) → G.maxDegree = 2 →
    (∀ i, (Finset.univ.filter fun v => f v = i).card = 3) →
    (∀ u v w, G.Adj u v → G.Adj u w → v ≠ w → f v ≠ f w) →
    ∃ c : Fin k → V, (∀ i, f (c i) = i) ∧ ∀ i j, ¬ G.Adj (c i) (c j) := by
  sorry

end OMA.S_mo_198811
