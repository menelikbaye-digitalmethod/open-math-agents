import Mathlib

/-!
OEIS A331905: Number of spanning trees in the multigraph cube of an n-cycle.

Vertices are Fin n and multigraph edges are indexed by Fin n × Fin 3, where
edge (u, d) connects u to (u + d + 1) mod n. Self-loops and parallel edges
cannot belong to a spanning tree, while distinct parallel edges give distinct
spanning trees.

Theorem (Miezaki, Sloane 2020): For every n >= 1,
a(n) = 2 * n * A005822(n)^2 if n is even, and n * A005822(n)^2 if n is odd.
-/

namespace OMA.S_oeis_a331905

/-- Endpoints of multigraph edge `(u, d)` in the cube of the `n`-cycle:
`u` and `(u + d + 1) mod n`. -/
def edgeEndpoints (n : ℕ) (e : Fin n × Fin 3) : Fin n × Fin n :=
  (e.1, ⟨(e.1.val + e.2.val + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) e.1.isLt)⟩)

/-- Unordered vertex pair of a multigraph edge in the cube of the `n`-cycle. -/
def edgePair (n : ℕ) (e : Fin n × Fin 3) : Sym2 (Fin n) :=
  s((edgeEndpoints n e).1, (edgeEndpoints n e).2)

/-- Underlying simple graph formed by a subset of multigraph edges. -/
def inducedGraph (n : ℕ) (S : Finset (Fin n × Fin 3)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (edgePair n '' (S : Set (Fin n × Fin 3)))

/-- `S` forms a spanning tree of the multigraph cube of `C_n` when it contains no
self-loops, no two edges in `S` have the same pair of endpoints, and its
underlying simple graph is a tree. -/
def IsSpanningTree (n : ℕ) (S : Finset (Fin n × Fin 3)) : Prop :=
  (∀ e ∈ S, (edgeEndpoints n e).1 ≠ (edgeEndpoints n e).2) ∧
    Set.InjOn (edgePair n) (S : Set (Fin n × Fin 3)) ∧
    (inducedGraph n S).IsTree

/-- `a(n)` is OEIS A331905: number of spanning trees in the multigraph cube of
the `n`-cycle. -/
noncomputable def a (n : ℕ) : ℕ :=
  letI := Classical.propDecidable
  (Finset.univ.filter (fun S : Finset (Fin n × Fin 3) => IsSpanningTree n S)).card

/-- OEIS A005822, defined via its generating function
`x * (1 - x^2) * (x^4 + x^3 - x^2 + x + 1) / (x^8 - 4*x^6 - x^4 - 4*x^2 + 1)`. -/
def A005822 : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | 4 => 4
  | 5 => 11
  | 6 => 16
  | 7 => 49
  | n + 8 =>
    4 * A005822 (n + 6) + A005822 (n + 4) + 4 * A005822 (n + 2) - A005822 n

/-- For `n ≥ 1`, `a(n) = 2 * n * A005822(n)^2` if `n` is even, or
`n * A005822(n)^2` if `n` is odd. -/
theorem main :
    ∀ n : ℕ,
      1 ≤ n →
        (a n : ℤ) = (if n % 2 = 0 then (2 : ℤ) else 1) * (n : ℤ) * A005822 n ^ 2 := by
  sorry

end OMA.S_oeis_a331905
