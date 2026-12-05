import Mathlib

/-!
# A081199: collinear 4-point sets in the n-dimensional 4 X 4 X ... X 4 grid

Source: https://oeis.org/A081199
Credit: @ivillar

Status: open conjecture (R. H. Hardin, May 24 2010), as listed in the entry.

A081199 (offset 0, Paul Barry, Mar 11 2003): 5th binomial transform of (0,1,0,1,...), A000035;
data 0, 1, 10, 76, 520, 3376, 21280, ...

Comment of the entry: Conjecture (verified up to a(9)): Number of collinear 4-tuples of points in a
4 X 4 X 4 X ... n-dimensional cubic grid. - R. H. Hardin, May 24 2010

Formalization notes:
* The grid is `Fin n → Fin 4` (n coordinates, each 0..3). A 4-tuple of points is counted as a set
  of 4 distinct grid points (each unordered set once).
* A finite set of points is collinear when it has two distinct points a, b such that every point z
  of the set has z - a parallel to b - a; in coordinates, all two-coordinate minors
  (z_i - a_i)(b_j - a_j) - (z_j - a_j)(b_i - a_i) vanish (computed in ℤ).
* `bt f` is the binomial transform n -> Sum_{j=0..n} C(n, j) f(j), and A081199 is its 5th iterate
  applied to (0, 1, 0, 1, ...) = (n mod 2).
* `main` is the conjecture: for every n >= 0 the number of collinear 4-point sets is A081199(n).
-/

namespace OMA.S_oeis_a081199

/-- The points of the n-dimensional grid with coordinates in {0, 1, 2, 3}. -/
abbrev Grid (n : ℕ) := Fin n → Fin 4

/-- A set of grid points is collinear: two distinct points a, b of the set such that, for every
point z of the set, z - a is parallel to b - a (all two-coordinate minors vanish). -/
def Collinear {n : ℕ} (s : Finset (Grid n)) : Prop :=
  ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∀ z ∈ s, ∀ i j : Fin n,
    ((z i : ℤ) - a i) * ((b j : ℤ) - a j) = ((z j : ℤ) - a j) * ((b i : ℤ) - a i)

open Classical in
/-- The number of collinear sets of 4 distinct points of the grid. -/
noncomputable def collinearCount (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun s : Finset (Grid n) => s.card = 4 ∧ Collinear s)).card

/-- The binomial transform: n -> Sum_{j=0..n} C(n, j) f(j). -/
def bt (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (n + 1), (n.choose j : ℤ) * f j

/-- A081199: the 5th binomial transform of (0, 1, 0, 1, ...). -/
def a : ℕ → ℤ := bt^[5] (fun n => ((n % 2 : ℕ) : ℤ))

/-- Hardin's conjecture: A081199(n) counts the collinear 4-point sets of the 4^n grid. -/
theorem main : ∀ n : ℕ, (collinearCount n : ℤ) = a n := by
  sorry

end OMA.S_oeis_a081199
