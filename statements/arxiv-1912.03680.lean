import Mathlib

/-!
# Analytic properties of sextet polynomials of hexagonal systems

Source: https://arxiv.org/abs/1912.03680 (Guanru Li, Lily Li Liu, Yi Wang), Conjecture 4.1
Credit: @xor2k

Definitions of the source (Section 1). 'A benzenoid system or hexagonal system is a finite connected
plane graph without cut vertices in which every interior face is bounded by a regular hexagon of
side length 1.' Let `H` be a hexagonal system with at least one Kekule structure (perfect matching).
A Clar cover of `H` is a spanning subgraph of `H` each connected component of which is either a
hexagon or an edge. A resonant pattern of `H` is a set of hexagons of a Clar cover of `H`. The Clar
number `C(H)` is the maximum number of hexagons in a resonant pattern. The sextet polynomial is
`sigma(H, x) = sum_{k=0}^{C(H)} s(H, k) x^k`, where `s(H, k)` is the number of resonant patterns of
`H` having precisely `k` hexagons and `s(H, 0) = 1`. Section 2: a sequence `a_0, ..., a_n` is
log-concave if `a_{k-1} a_{k+1} ≤ a_k^2` for `0 < k < n`.

Conjecture 4.1 of the source: 'The sextet polynomial of a hexagonal system has log-concave
coefficients.'

Reading choices.
* Hexagonal lattice: the points of the triangular lattice are `ℤ × ℤ` (basis vectors at 60 degrees,
  the six unit vectors are `unitVec`). The points `(a, b)` with `3 ∣ a - b` are the centres of the
  hexagons, the other points are the vertices of the hexagonal lattice; the hexagon with centre `c`
  has the six corners `c + d`, `d ∈ unitVec`, and two corners of it are joined by an edge iff they
  differ by a unit vector. Two hexagons share an edge iff their centres differ by a vector of
  `cellDir`; otherwise they have no point in common.
* A hexagonal system is a finite set of hexagons of the hexagonal lattice glued along edges (a
  plane graph all of whose interior faces are regular hexagons of side 1 is a part of the lattice).
  Here it is given by its nonempty finite set `H` of hexagon centres: `H` is connected under
  sharing an edge (this gives a connected graph without cut vertices), and every bounded face of
  the union of the hexagons is a hexagon of `H`. The last condition is written with the Euler
  formula: the graph with `V` vertices and `E` edges is connected and plane, its faces are the
  outer face, the `h` hexagons of `H` and the other bounded faces (holes), so there is no hole iff
  `V - E + h = 1`. `dedges H` holds every edge in both directions, hence the equation
  `2 V + 2 h = card (dedges H) + 2`.
* The graph of `H` has the corners of the hexagons of `H` as vertices and the sides of the hexagons
  of `H` as edges. The hexagon components of a Clar cover are hexagons of `H` (a 6-cycle of the graph
  bounds a lattice hexagon, which belongs to `H` because there are no holes), they are pairwise
  disjoint, and the edge components form a perfect matching of the graph that remains after the
  vertices of these hexagons are deleted. So `S` is a resonant pattern iff `S ⊆ H`, the hexagons of
  `S` are pairwise disjoint, and the graph of `H` minus the corners of the hexagons of `S` has a
  perfect matching `M` (a set of edges, each given in one direction, that covers every remaining
  vertex exactly once; the empty matching if no vertex remains).
* `s H 0 = 1` as in the source; for `k ≥ 1`, `s H k` is the number of resonant patterns with `k`
  hexagons (it is `0` for every `k ≥ 1` if `H` has no Kekule structure, and the claim is then
  trivial). Log-concave coefficients: `s(H,k) s(H,k+2) ≤ s(H,k+1)^2` for all `k ≥ 0`; beyond the
  degree `C(H)` this holds trivially because `s(H,k+2) = 0`.
-/

namespace OMA.S_arxiv_1912_03680

/-- The six unit vectors of the triangular lattice `ℤ × ℤ`. -/
def unitVec : Finset (ℤ × ℤ) := {(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)}

/-- The six differences between the centres of two hexagons that share an edge. -/
def cellDir : Finset (ℤ × ℤ) := {(2, -1), (1, 1), (-1, 2), (-2, 1), (-1, -1), (1, -2)}

/-- The six corners of the hexagon with centre `c`. -/
def corners (c : ℤ × ℤ) : Finset (ℤ × ℤ) := unitVec.image fun d => c + d

/-- The vertices of the graph of the set `H` of hexagons. -/
def verts (H : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) := H.biUnion corners

/-- The edges of the graph of `H`, each in both directions: two corners of one hexagon of `H`
that differ by a unit vector. -/
def dedges (H : Finset (ℤ × ℤ)) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  H.biUnion fun c => (corners c ×ˢ corners c).filter fun p => p.2 - p.1 ∈ unitVec

/-- `H` is (the set of hexagon centres of) a hexagonal system. -/
def IsHexagonalSystem (H : Finset (ℤ × ℤ)) : Prop :=
  H.Nonempty ∧ (∀ c ∈ H, (3 : ℤ) ∣ c.1 - c.2) ∧
    (∀ c ∈ H, ∀ d ∈ H, Relation.ReflTransGen (fun x y => y ∈ H ∧ y - x ∈ cellDir) c d) ∧
    2 * (verts H).card + 2 * H.card = (dedges H).card + 2

/-- `S` is a resonant pattern of `H`. -/
def IsResonant (H S : Finset (ℤ × ℤ)) : Prop :=
  S ⊆ H ∧ (∀ c ∈ S, ∀ d ∈ S, c ≠ d → Disjoint (corners c) (corners d)) ∧
    ∃ M : Finset ((ℤ × ℤ) × (ℤ × ℤ)), M ⊆ dedges H ∧
      (∀ e ∈ M, e.1 ∉ verts S ∧ e.2 ∉ verts S) ∧
      ∀ v ∈ verts H, v ∉ verts S → ∃! e, e ∈ M ∧ (e.1 = v ∨ e.2 = v)

/-- The coefficient `s(H, k)` of the sextet polynomial. -/
noncomputable def s (H : Finset (ℤ × ℤ)) (k : ℕ) : ℕ :=
  if k = 0 then 1 else Set.ncard {S : Finset (ℤ × ℤ) | IsResonant H S ∧ S.card = k}

/-- Conjecture 4.1: the sextet polynomial of a hexagonal system has log-concave coefficients. -/
theorem main : ∀ H : Finset (ℤ × ℤ), IsHexagonalSystem H →
    ∀ k : ℕ, s H k * s H (k + 2) ≤ s H (k + 1) ^ 2 := by
  sorry

end OMA.S_arxiv_1912_03680
