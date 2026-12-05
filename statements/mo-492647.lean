import Mathlib

namespace OMA.S_mo_492647

/-- A perfect matching on the points `0, 1, ..., m - 1` (listed in clockwise order on a
circle), encoded as the fixed-point-free involution sending each point to its partner.
The edges of the matching are the pairs `{u, σ u}`. -/
def IsPerfectMatching {m : ℕ} (σ : Equiv.Perm (Fin m)) : Prop :=
  ∀ u, σ (σ u) = u ∧ σ u ≠ u

/-- The matching is noncrossing: no two edges `{a, σ a}` and `{b, σ b}` interleave as
`a < b < σ a < σ b`. -/
def IsNoncrossing {m : ℕ} (σ : Equiv.Perm (Fin m)) : Prop :=
  ∀ a b : Fin m, a < b → b < σ a → σ a < σ b → False

/-- Does a peeling sequence always exist for the noncrossing perfect matchings on `2n`
points? A peeling sequence is a linear ordering `M_(1), ..., M_(N)` of all noncrossing
perfect matchings together with `n`-element sets `S_1, ..., S_N` such that `M_(i)` has no
edge inside `S_i`, while every later matching `M_(j)`, `j > i`, has an edge inside `S_i`.
It is encoded as a list of pairs `(M_(i), S_i)`; `List.Pairwise` ranges over all `i < j`.
The conjecture asserts that a peeling sequence exists for every `n`. -/
theorem main : ∀ n : ℕ, ∃ L : List (Equiv.Perm (Fin (2 * n)) × Finset (Fin (2 * n))),
    (L.map Prod.fst).Nodup ∧
    (∀ σ : Equiv.Perm (Fin (2 * n)),
      σ ∈ L.map Prod.fst ↔ IsPerfectMatching σ ∧ IsNoncrossing σ) ∧
    (∀ p ∈ L, p.2.card = n ∧ ∀ u, ¬ (u ∈ p.2 ∧ p.1 u ∈ p.2)) ∧
    L.Pairwise (fun p q => ∃ u ∈ p.2, q.1 u ∈ p.2) := by
  sorry

end OMA.S_mo_492647
