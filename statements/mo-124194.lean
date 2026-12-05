import Mathlib

/-!
# Removing a small independent set and a clique from a graph with no large independent set

Source: https://mathoverflow.net/questions/124194 (asked by TOM)

Let `G` be a graph on `2M` vertices whose largest independent set has at most `M` elements. The
question asks: is it true that there exist `2m` vertices `v₁, ..., v_{2m}` (for some `m ≤ M`)
such that
1. the induced subgraph on `v₁, ..., v_{m-1}` is an independent set;
2. the induced subgraph on `v_m, ..., v_{2m}` is a clique;
3. removing these `2m` vertices from `G` leaves a graph with no independent set larger than
   `M - m`?

Formalization notes:
* The vertex set is `Fin (2 * M)`; the `2m` distinct vertices are given as two disjoint finite
  sets `I` (of size `m - 1`, the independent part) and `K` (of size `m + 1`, the clique part).
* The indexing `v_m, ..., v_{2m}` only makes sense for `m ≥ 1`, so we require `1 ≤ m ≤ M`
  (for `m = 0` the third condition would just restate the hypothesis).
* `main` is the affirmative claim, for every `M ≥ 1`.
-/

namespace OMA.S_mo_124194

/-- `S` is an independent set of `G`. -/
def Indep {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y

/-- The claimed decomposition exists for every graph on `2M` vertices with independence number
at most `M`. -/
theorem main : ∀ M : ℕ, 1 ≤ M → ∀ G : SimpleGraph (Fin (2 * M)),
    (∀ S : Finset (Fin (2 * M)), Indep G S → S.card ≤ M) →
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ M ∧ ∃ I K : Finset (Fin (2 * M)), Disjoint I K ∧
      I.card = m - 1 ∧ K.card = m + 1 ∧ Indep G I ∧
      (∀ x ∈ K, ∀ y ∈ K, x ≠ y → G.Adj x y) ∧
      ∀ S : Finset (Fin (2 * M)), Disjoint S (I ∪ K) → Indep G S → S.card ≤ M - m := by
  sorry

end OMA.S_mo_124194
