import Mathlib

/-!
# A160420: the toothpick structure drawn with toothpicks of length 4

Source: https://oeis.org/A160420, with https://oeis.org/A147614 and https://oeis.org/A139250

OEIS name of A160420: Number of ON cells at n-th stage in simple 2-dimensional cellular automaton
whose skeleton is the same network as the toothpick structure of A139250 but with toothpicks of
length 4. Comment in the entry: a(n) is also the number of grid points that are covered after n-th
stage by an polyedge as the toothpick structure of A139250, but with toothpicks of length 4.
Offset 0; data 0, 5, 13, 27, 41, 57, 85, 123, 149, 165, 193, 233, ...

Conjecture (R. J. Mathar, Jan 22 2010): a(n) = A147614(n)+2*A139250(n).
The entry adds that the conjecture is true: each toothpick covers exactly two more grid points
than the corresponding toothpick in A147614.

A139250, the toothpick sequence (offset 0; data 0, 1, 3, 7, 11, 15, 23, 35, ...): a toothpick is a
copy of the closed interval [-1,1]; at stage 0 there are no toothpicks; at stage 1 one toothpick
is placed in the vertical direction; call an endpoint of a toothpick exposed if it does not touch
any other toothpick; at each further stage new toothpicks are placed so that their midpoints
touch every exposed endpoint (this is the form of the growth rule given in the entry). Each new
toothpick is perpendicular to the toothpick whose endpoint it is placed on (a collinear one would
overlap it). a(n) is the number of toothpicks after n stages.

A147614 (offset 0; data 0, 3, 7, 13, 19, 27, 39, ...): the number of grid points that are covered
after n-th stage of A139250, assuming the toothpicks have length 2.

Formalization. The first toothpick has its midpoint at the origin, so all midpoints and endpoints
are points of the grid Z x Z. A toothpick is recorded as its midpoint c and its orientation
(true = vertical, false = horizontal). The point at signed distance j from c along the toothpick
is pt c v j. A toothpick of length 2 with midpoint c covers exactly the three grid points at
distance -1, 0, 1 from c, and a grid point touches it exactly when it is one of these three
points; this is how touching is tested in exposedEnds. Stage n + 1 is stage n together with the
new toothpicks (the rule never creates a toothpick twice, and a configuration is a finite set).

The structure of A160420 is the same network with every toothpick of length 4: the toothpick with
midpoint c becomes the toothpick of length 4 with midpoint 2c and the same orientation (the
structure scaled by 2), which covers the five grid points at distance -2, ..., 2 from 2c.
A160420(n) is the number of grid points covered by these toothpicks after n stages.
Evaluated, the three definitions below reproduce the listed terms of all three sequences for
n = 0, ..., 19.
-/

namespace OMA.S_oeis_a160420

/-- A toothpick: its midpoint in the grid and its orientation (true = vertical). -/
abbrev Toothpick := (ℤ × ℤ) × Bool

/-- The grid point at signed distance j from the point c in the direction of orientation v. -/
def pt (c : ℤ × ℤ) (v : Bool) (j : ℤ) : ℤ × ℤ :=
  if v then (c.1, c.2 + j) else (c.1 + j, c.2)

/-- The grid points covered by the toothpick of length 2k with midpoint c and orientation v:
the points at distance i - k from c for i = 0, ..., 2k, i.e. at every distance from -k to k. -/
def cover (k : ℕ) (c : ℤ × ℤ) (v : Bool) : Finset (ℤ × ℤ) :=
  (Finset.range (2 * k + 1)).image fun i : ℕ => pt c v ((i : ℤ) - k)

/-- The exposed endpoints of the toothpick t (of length 2) in the configuration S: the endpoints
of t that touch no other toothpick of S. -/
def exposedEnds (S : Finset Toothpick) (t : Toothpick) : Finset (ℤ × ℤ) :=
  ({pt t.1 t.2 (-1), pt t.1 t.2 1} : Finset (ℤ × ℤ)).filter
    fun e => ∀ u ∈ S, u ≠ t → e ∉ cover 1 u.1 u.2

/-- One stage of growth: at every exposed endpoint a new perpendicular toothpick is placed with
its midpoint there. -/
def step (S : Finset Toothpick) : Finset Toothpick :=
  S ∪ S.biUnion fun t => (exposedEnds S t).image fun e => (e, !t.2)

/-- The toothpick structure of A139250 after n stages. -/
def stage : ℕ → Finset Toothpick
  | 0 => ∅
  | 1 => {((0, 0), true)}
  | n + 2 => step (stage (n + 1))

/-- A139250: the number of toothpicks after n stages. -/
def A139250 (n : ℕ) : ℕ := (stage n).card

/-- A147614: the number of grid points covered after n stages (toothpicks of length 2). -/
def A147614 (n : ℕ) : ℕ := ((stage n).biUnion fun t => cover 1 t.1 t.2).card

/-- A160420: the number of grid points covered after n stages by the same network with
toothpicks of length 4. -/
def A160420 (n : ℕ) : ℕ :=
  ((stage n).biUnion fun t => cover 2 (2 * t.1.1, 2 * t.1.2) t.2).card

/-- Mathar's relation a(n) = A147614(n) + 2*A139250(n), for every n. -/
theorem main : ∀ n : ℕ, A160420 n = A147614 n + 2 * A139250 n := by
  sorry

end OMA.S_oeis_a160420
