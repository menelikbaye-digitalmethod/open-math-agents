import Mathlib

/-!
# A391632: Number of mutual-visibility sets in the n-Andrásfai graph.

Source: https://oeis.org/A391632
Credit: @xor2k

Andrew Howroyd (Jan 12 2026), in the formula section of A391632:
  Conjectured g.f.: x*(4 - 19*x + 33*x^2 - 40*x^3 + 8*x^4)/(1 - 10*x + 29*x^2 - 32*x^3 + 8*x^4).

Conventions:
* The n-Andrásfai graph And(n) (n ≥ 1) is the Cayley (circulant) graph on the cyclic group
  Z_(3n-1) whose connection set is the set of residues congruent to 1 mod 3: u and v are
  adjacent iff v - u (taken in 0..3n-2) is ≡ 1 mod 3. The cyclic group Z_(3n-1) is modelled by
  `Fin (3 * n - 1)` with its modular addition and subtraction; the relation is symmetrized by
  `SimpleGraph.fromRel` (the connection set is closed under negation anyway, since 3n-1 ≡ 2 mod 3).
* A set S of vertices is a mutual-visibility set if every two distinct vertices u, v of S are
  joined by a shortest u,v-path whose internal vertices are not in S. A shortest path is a walk
  of length `G.dist u v`; its internal vertices are its support without the first and the last
  vertex.
* `a n` is the number of mutual-visibility sets (all subsets of the vertex set, the empty set
  included) of And(n), for n ≥ 1 (offset 1).
* The g.f. is stated for the series with constant term 0 and coefficient a(n) at X^n for n ≥ 1,
  as an identity of formal power series over ℤ:
  (1 - 10X + 29X^2 - 32X^3 + 8X^4) * (∑ a(n) X^n) = X (4 - 19X + 33X^2 - 40X^3 + 8X^4).

Numerical check: a Python copy of the definitions (breadth-first search distances, all subsets)
gives 4, 21, 127, 749, 4455 for n = 1..5 and the equivalent common-neighbour condition gives
26725 for n = 6; compared with DATA: identical for the first 6 terms (the g.f. reproduces all
23 DATA terms).
-/

namespace OMA.S_oeis_a391632

/-- The n-Andrásfai graph on `Z_(3n-1)`: `u ~ v` iff `v - u ≡ 1 (mod 3)`. -/
def andrasfai (n : ℕ) : SimpleGraph (Fin (3 * n - 1)) :=
  SimpleGraph.fromRel fun u v => (v - u).val % 3 = 1

/-- `S` is a mutual-visibility set of `G`: any two distinct vertices of `S` are joined by a
shortest path whose internal vertices avoid `S`. -/
def IsMutualVisibilitySet {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
    ∃ p : G.Walk u v, p.length = G.dist u v ∧ ∀ w ∈ p.support.tail.dropLast, w ∉ S

/-- A391632: the number of mutual-visibility sets in the n-Andrásfai graph. -/
noncomputable def a (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun S : Finset (Fin (3 * n - 1)) =>
    IsMutualVisibilitySet (andrasfai n) S).card

open PowerSeries in
/-- Howroyd's conjectured rational generating function. -/
theorem main :
    (1 - 10 * X + 29 * X ^ 2 - 32 * X ^ 3 + 8 * X ^ 4 : PowerSeries ℤ) *
        PowerSeries.mk (fun n => if n = 0 then 0 else (a n : ℤ)) =
      X * (4 - 19 * X + 33 * X ^ 2 - 40 * X ^ 3 + 8 * X ^ 4) := by
  sorry

end OMA.S_oeis_a391632
