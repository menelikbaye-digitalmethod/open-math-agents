import Mathlib

namespace OMA.S_oeis_a298036

/-!
# OEIS A298036

Coordination sequence of Dual(4.6.12) tiling (the kisrhombille tiling, i.e. the barycentric
subdivision of the regular triangular lattice) with respect to a 12-valent node.

The vertices of Dual(4.6.12) consist of:
- 12-valent vertices `V(a, b)` for `(a, b) in Z x Z` (vertices of the triangular lattice),
- 4-valent vertices `E0(a, b)`, `E1(a, b)`, `E2(a, b)` (midpoints of the three edge families
  `(a,b)-(a+1,b)`, `(a,b)-(a,b+1)`, `(a,b)-(a+1,b+1)`),
- 6-valent vertices `T0(a, b)`, `T1(a, b)` (centroids of the two triangle families
  `{(a,b),(a+1,b),(a+1,b+1)}` and `{(a,b),(a,b+1),(a+1,b+1)}`).

OEIS Comment:
  Conjecture: For n>0, a(n)=6n if n even, otherwise 12n.
-/

/-- Vertex type of the Dual(4.6.12) (kisrhombille) tiling. -/
inductive Dual4612Vertex : Type
  | V  (a b : ℤ)
  | E0 (a b : ℤ)
  | E1 (a b : ℤ)
  | E2 (a b : ℤ)
  | T0 (a b : ℤ)
  | T1 (a b : ℤ)
  deriving DecidableEq

/-- Directed adjacency list of a vertex in the Dual(4.6.12) tiling graph. -/
def adjList : Dual4612Vertex → List Dual4612Vertex
  | .V a b =>
      [.E0 a b, .E0 (a - 1) b, .E1 a b, .E1 a (b - 1), .E2 a b, .E2 (a - 1) (b - 1),
       .T0 a b, .T0 (a - 1) b, .T0 (a - 1) (b - 1),
       .T1 a b, .T1 a (b - 1), .T1 (a - 1) (b - 1)]
  | .E0 a b => [.V a b, .V (a + 1) b, .T0 a b, .T1 a (b - 1)]
  | .E1 a b => [.V a b, .V a (b + 1), .T1 a b, .T0 (a - 1) b]
  | .E2 a b => [.V a b, .V (a + 1) (b + 1), .T0 a b, .T1 a b]
  | .T0 a b => [.V a b, .V (a + 1) b, .V (a + 1) (b + 1),
                .E0 a b, .E1 (a + 1) b, .E2 a b]
  | .T1 a b => [.V a b, .V a (b + 1), .V (a + 1) (b + 1),
                .E1 a b, .E0 a (b + 1), .E2 a b]

/-- The Dual(4.6.12) tiling as a `SimpleGraph`. -/
def dual4612Graph : SimpleGraph Dual4612Vertex where
  Adj u v := v ∈ adjList u
  symm := ⟨fun u v h => by
    cases u <;> cases v <;> simp [adjList] at h ⊢ <;> omega⟩
  loopless := ⟨fun u h => by
    cases u <;> simp [adjList] at h⟩

/-- The 12-valent origin vertex of Dual(4.6.12). -/
def origin : Dual4612Vertex := .V 0 0

/-- OEIS A298036: number of vertices at graph distance `n` from the 12-valent origin in
the Dual(4.6.12) tiling. -/
noncomputable def a298036 (n : ℕ) : ℕ :=
  Set.ncard {v : Dual4612Vertex | dual4612Graph.edist origin v = (n : ENat)}

/-- Conjecture (OEIS A298036): For `n > 0`, `a(n) = 6*n` if `n` is even, otherwise `12*n`. -/
theorem main :
    ∀ n : ℕ, 0 < n → a298036 n = if Even n then 6 * n else 12 * n := by
  sorry

end OMA.S_oeis_a298036
