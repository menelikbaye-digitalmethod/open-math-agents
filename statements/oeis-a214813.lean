import Mathlib

/-!
# A214813: Maximal contact number of a subset of n balls from the face-centered cubic lattice.

Source: https://oeis.org/A214813
Credit: @sobrien032

Definition (N. J. A. Sloane, 2012, revision 32):
`a n` is the greatest number of touching pairs in a packing of exactly `n` unit
balls with centers in the face-centered cubic lattice. `b n` is the same maximum
over all packings of exactly `n` unit balls in Euclidean three-space. Packings
have disjoint interiors and may have touching boundaries. The centers are
indexed by `Fin n`; separation requires distinct centers, and each unordered
pair is counted once by using the increasing pair of indices.

We use the Cartesian model of the f.c.c. lattice with centers
`√2 (x, y, z)` for integers `x, y, z` of even coordinate sum. The shortest
nonzero vector has length 2. The lattice definition uses the unscaled integer
coordinates, where squared distance 2 means tangency and squared distance at
least 2 means non-overlap. An unrestricted center is a real Cartesian triple,
where the corresponding squared-distance threshold is 4. In both cases a
natural-number supremum represents a maximum. The possible contact counts
are bounded by the number of index pairs, and packings exist for each size by
taking sufficiently spaced centers on a line.

The offset `1,3` records that indexing starts at 1 and the third term is
the first to exceed 1 in absolute value. The equality ranges over
`1 ≤ n ≤ 9`. The geometric definition determines the sequence. The displayed
terms are 0, 1, 3, 6, 9, 12, 15, 18, 21, with the fifth term disputed in
Mathar's comment. The following is the exact conjecture comment. The
contextual inequalities also appear in `main`.

"If b(n) denotes the maximal contact number of any arrangement of n balls then it is conjectured that a(n) = b(n) for n <= 9. It is also known that b(10)>=25, b(11)>=29, b(12)>=33 and of course b(13) >= a(13) >= 36. [Bezdek 2012]"
-/

namespace OMA.S_oeis_a214813

/-- Squared Cartesian distance between two triples. -/
def sqDist {R : Type*} [CommRing R] (p q : R × R × R) : R :=
  (p.1 - q.1)^2 + (p.2.1 - q.2.1)^2 + (p.2.2 - q.2.2)^2

/-- The integer coordinate model of the face-centered cubic lattice. -/
def inFCC (p : ℤ × ℤ × ℤ) : Prop :=
  Even (p.1 + p.2.1 + p.2.2)

/-- Increasing index pairs, one for each unordered pair of balls. -/
def pairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun ij => ij.1 < ij.2

/-- The pairs whose balls touch. -/
def contacts {n : ℕ} (touches : Fin n → Fin n → Prop) [DecidableRel touches] :
    Finset (Fin n × Fin n) :=
  (pairs n).filter fun ij => touches ij.1 ij.2

/-- The maximum contact number among face-centered cubic packings. -/
noncomputable def a (n : ℕ) : ℕ :=
  sSup {k | ∃ p : Fin n → ℤ × ℤ × ℤ,
    (∀ i, inFCC (p i)) ∧
    (∀ i j, i ≠ j → 2 ≤ sqDist (p i) (p j)) ∧
    k = (contacts fun i j => sqDist (p i) (p j) = 2).card}

open Classical in
/-- The maximum contact number among arbitrary packings in Euclidean three-space. -/
noncomputable def b (n : ℕ) : ℕ :=
  sSup {k | ∃ p : Fin n → ℝ × ℝ × ℝ,
    (∀ i j, i ≠ j → 4 ≤ sqDist (p i) (p j)) ∧
    k = (contacts fun i j => sqDist (p i) (p j) = 4).card}

/-- The conjectured equality and the four stated lower bounds. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → n ≤ 9 → a n = b n) ∧
    25 ≤ b 10 ∧ 29 ≤ b 11 ∧ 33 ≤ b 12 ∧ a 13 ≤ b 13 ∧ 36 ≤ a 13 := by
  sorry

end OMA.S_oeis_a214813
