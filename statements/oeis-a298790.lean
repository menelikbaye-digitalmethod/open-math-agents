import Mathlib

/-!
# A298790: Partial sums of A298788.

Source: https://oeis.org/A298790
Credit: @kristianstoyl

Formula section of A298790, verbatim:
  Conjectures from Colin Barker, Jan 29 2018:
  G.f.: (1 + x)^2*(1 + x + 4*x^2 + x^3 + x^4) / ((1 - x)^3*(1 + x + x^2)^2).
  a(n) = a(n-1) + 2*a(n-3) - 2*a(n-4) - a(n-6) + a(n-7) for n>6.

The sequences involved.
* A298788 (offset 0, data 1, 3, 7, 12, 13, 17, 24, 23, 27, 36, 33, 37, 48, ...): Coordination
  sequence for bey tiling (or net) with respect to a trivalent node.
* A298790 (offset 0, data 1, 4, 11, 23, 36, 53, 77, 100, 127, 163, 196, 233, ...): partial sums
  of A298788, a(n) = A298788(0) + ... + A298788(n) (the number of nodes at distance at most n).

Formalisation of the bey net. This is the model of the statement of the conjectures in A298788
itself (statements/oeis-a298788.lean), which follows the adjacency program of Rémy Sigrist linked
from A298788. That program uses horizontal lines of ordinates 6j, 6j+2, 6j+3, 6j+5; number them
consecutively 4j through 4j+3. An edge joins consecutive columns on every line. Vertical edges
across an odd-numbered line are unrestricted; above line 2j they occur precisely at columns
congruent to j modulo 2. The root is Sigrist's vertex (1,0), a trivalent node. Here coordinates
are (line, column minus 1), so the root is (0,0). `ball n` is the set of nodes at graph distance
at most n from the root, and the coordination sequence is c(0) = 1,
c(n+1) = |ball (n+1)| - |ball n|.

The generating function identity is stated in the ring of formal power series over the
integers, with the denominator cleared (its constant term is 1, so this is equivalent to the
quotient form). The recurrence is stated for every n > 6 exactly as written; for those n all
indices n-1, ..., n-7 are natural numbers, so there is no truncated subtraction. Both
conjectures of the quoted block are stated, as a conjunction.

Data check (Lean evaluation). The model reproduces all 58 DATA terms of A298788 (the sizes of
the successive spheres, computed by breadth-first search with `neighbors`), and their partial
sums reproduce all 49 DATA terms of A298790 (n = 0..48). The literal definitions `c n` and
`a n` below were evaluated for n = 0..7 and agree with the DATA.
-/

namespace OMA.S_oeis_a298790

abbrev Vertex := ℤ × ℤ

/-- Is there an edge between (r, u) and (r + 1, u)? -/
def vertical (r u : ℤ) : Prop := r % 2 = 1 ∨ (u + 1) % 2 = (r / 2) % 2

instance (r u : ℤ) : Decidable (vertical r u) := by unfold vertical; infer_instance

/-- The neighbours of a node of the bey net. -/
def neighbors (v : Vertex) : Finset Vertex :=
  let (r, u) := v
  {(r, u - 1), (r, u + 1)} ∪
    (if vertical r u then {(r + 1, u)} else ∅) ∪
    (if vertical (r - 1) u then {(r - 1, u)} else ∅)

/-- The nodes at distance at most n from the trivalent root (0,0). -/
def ball : ℕ → Finset Vertex
  | 0 => {(0, 0)}
  | n + 1 => ball n ∪ (ball n).biUnion neighbors

/-- A298788: the coordination sequence of the bey net with respect to the root. -/
def c : ℕ → ℤ
  | 0 => 1
  | n + 1 => ((ball (n + 1)).card : ℤ) - (ball n).card

/-- A298790(n), offset 0: the partial sums c(0) + ... + c(n) of A298788. -/
def a (n : ℕ) : ℤ := ∑ i ∈ Finset.range (n + 1), c i

/-- Colin Barker's two conjectures of January 29, 2018 for A298790. -/
theorem main :
    (PowerSeries.mk a *
        ((1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X + PowerSeries.X ^ 2) ^ 2) =
      (1 + PowerSeries.X) ^ 2 *
        (1 + PowerSeries.X + 4 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3 + PowerSeries.X ^ 4)) ∧
    (∀ n : ℕ, 6 < n →
      a n = a (n - 1) + 2 * a (n - 3) - 2 * a (n - 4) - a (n - 6) + a (n - 7)) := by
  sorry

end OMA.S_oeis_a298790
