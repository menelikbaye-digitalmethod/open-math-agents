import Mathlib

/-!
# Radius of gyration of square-lattice rectangles
Jensen's weighted coefficients (equations 2, 3 and 15, arXiv:cond-mat/0509714)
and the later coefficient and recurrence conjectures at https://oeis.org/A121782.
-/
namespace OMA.S_oeis_a121782

/-- Sum of squared doubled displacements from the center on a side of length a. -/
def side (a : ℕ) : ℤ := ∑ j ∈ Finset.range (a+1), (2*(j : ℤ)-a)^2

/-- Half-perimeter times the sum per pair of opposite sides. Symmetry places
the boundary vertex centroid at (a/2,b/2). The two corners on each side are
included in side; the other two sides supply their interior vertices. -/
def moment (a b : ℕ) : ℤ :=
  (a+b : ℤ) * (side a + ((b : ℤ)-1)*a^2 + side b + ((a : ℤ)-1)*b^2)

def a (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n-1), moment (i+1) (n-(i+1))

/-- Coefficients of the numerator 2x²(1+x)²(4+x). -/
def numerator : List ℤ := [0,0,8,18,12,2]

/-- Coefficients of (1-x)^6 times the generating series, with negative subscripts zero. -/
def productCoeff (n : ℕ) : ℤ :=
  let b (j : ℕ) := if j ≤ n then a (n-j) else 0
  b 0 - 6*b 1 + 15*b 2 - 20*b 3 + 15*b 4 - 6*b 5 + b 6

theorem main : (∀ n : ℕ, 3*a n = (n : ℤ)^2*(n-1)*(n^2+2)) ∧
    (∀ n : ℕ, productCoeff n = numerator[n]?.getD 0) := by
  sorry

end OMA.S_oeis_a121782
