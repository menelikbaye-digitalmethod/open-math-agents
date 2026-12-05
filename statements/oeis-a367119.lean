import Mathlib

/-!
# A367119: edges formed by all chords of a subdivided triangle

Source: https://oeis.org/A367119 (offset zero).
Sequence and conjecture: Scott R. Shannon and N. J. A. Sloane, November 2023.
Formalization: 7fff-zip with Codex (gpt-6-astra).

We use the finite incidence model of the arrangement in general position.
There are three corner points and n interior points on each of the three sides.
The side indexed by i is opposite corner i. A proper chord is an unordered
pair of points not lying on a single side. An interior crossing is an unordered
four-set with no three points on one side: the diagonals of its convex
quadrilateral are the unique crossing pair. General position says that
these crossings are distinct and no third chord passes through one.

The boundary contributes 3*n+3 edges. Each proper chord contributes its first
piece and one further piece for each crossing on it. Thus counting the
boundary points, proper chords, and two incidences per crossing counts
exactly the edges of the subdivided planar drawing. The equilateral shape
and the particular positions of the side points do not affect these incidences.
The definitions below enumerate these finite sets; they do not assume a
formula for their cardinalities.
-/

namespace OMA.S_oeis_a367119

abbrev Point (n : ℕ) := Fin 3 ⊕ (Fin 3 × Fin n)

def side (n : ℕ) (i : Fin 3) : Finset (Point n) :=
  (Finset.univ.erase i).disjSum ({i} ×ˢ Finset.univ)

def chords (n : ℕ) : Finset (Finset (Point n)) :=
  (Finset.univ.powersetCard 2).filter fun c => ∀ i : Fin 3, ¬ c ⊆ side n i

def crossings (n : ℕ) : Finset (Finset (Point n)) :=
  (Finset.univ.powersetCard 4).filter fun q => ∀ i : Fin 3, (q ∩ side n i).card ≤ 2

def a (n : ℕ) : ℕ :=
  Fintype.card (Point n) + (chords n).card + 2 * (crossings n).card

theorem main : ∀ n : ℕ,
    (a n : ℚ) = (3 / 2 : ℚ) * (3 * (n : ℚ)^4 + 4 * (n : ℚ)^3 +
      3 * (n : ℚ)^2 + 4 * (n : ℚ) + 2) := by
  sorry

end OMA.S_oeis_a367119
