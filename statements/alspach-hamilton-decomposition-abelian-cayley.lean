import Mathlib

/-!
# Alspach's conjecture: Hamilton decompositions of Cayley graphs of abelian groups

Source: B. Alspach, Research problem 59, Discrete Math. 50 (1984) (catalogue entry
`alspach-hamilton-decomposition-abelian-cayley`).
Credit: @sirrenderstudios

Conjecture (Alspach): every connected `2k`-valent Cayley graph `Cay(A, S)` of a finite abelian
group `A` has a Hamilton decomposition, i.e. its edge set is the union of `k` edge-disjoint
Hamiltonian cycles. Known for `k = 2` (Bermond, Favaron and Maheo, 1989).

Conventions:
* `A` is a finite additive commutative group; the connection set is `S : Finset A` with `0 ∉ S`
  and `S` closed under negation. `Cay(A, S)` has `x ~ y` iff `y − x ∈ S`; it is built with
  `SimpleGraph.fromRel`, which under these hypotheses gives exactly that adjacency. Its valency is
  `S.card`, so `2k`-valent is `S.card = 2 * k`, with `k ≥ 1`.
* Connected is `G.Connected` (equivalently, `S` generates `A`).
* A Hamilton decomposition is a family of closed walks `c i : G.Walk (u i) (u i)`, `i : Fin k`,
  each a Hamiltonian cycle (`Walk.IsHamiltonianCycle`), with pairwise no common edge, and such that
  every edge of `G` lies on one of them.
-/

namespace OMA.S_alspach_hamilton_decomposition_abelian_cayley

/-- The Cayley graph `Cay(A, S)`: `x ~ y` iff `x ≠ y` and `y − x ∈ S` or `x − y ∈ S`. -/
def cayley {A : Type} [AddCommGroup A] (S : Finset A) : SimpleGraph A :=
  SimpleGraph.fromRel fun x y => y - x ∈ S

/-- Alspach's conjecture: every connected `2k`-valent Cayley graph of a finite abelian group is
the edge-disjoint union of `k` Hamiltonian cycles. -/
theorem main :
    ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : Finset A) (k : ℕ),
      1 ≤ k → (0 : A) ∉ S → (∀ s ∈ S, -s ∈ S) → S.card = 2 * k →
        (cayley S).Connected →
          ∃ (u : Fin k → A) (c : ∀ i, (cayley S).Walk (u i) (u i)),
            (∀ i, (c i).IsHamiltonianCycle) ∧
            (∀ i j, i ≠ j → ∀ e ∈ (c i).edges, e ∉ (c j).edges) ∧
            (∀ e ∈ (cayley S).edgeSet, ∃ i, e ∈ (c i).edges) := by
  sorry

end OMA.S_alspach_hamilton_decomposition_abelian_cayley
