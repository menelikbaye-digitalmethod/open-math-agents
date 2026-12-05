import Mathlib

/-!
# A358628: Square array A(i,j), i >= 0, j >= 0, read by antidiagonals: A(i,j) = Sum_{|X|=0..i} Sum_{|Y|=0..i} Product_{k=1..j} (1+X(k)+Y(k)), where X and Y are multi-indices of length j.

Source: https://oeis.org/A358628
Credit: @xor2k

Formula section of A358628 (unsigned, so by the author of the entry, Thomas J. Radley, Nov 27 2022):
  G.f. for column j (conjectured): Sum_{k=0..2*j} binomial(2*j,k)^2 * x^k / (1-x)^(3*j+1)
The statement below is exactly this sentence, for every j >= 0.

Not stated here (separate sentences of the entry): the comment
  It is conjectured that A(i,j) = binomial(i+j,j)^2 * p_j(i) for some polynomial function p_j(i) of degree j.
is a different conjecture of the entry (a divisibility statement about polynomials), and the
later formulas and comments of Per W. Alexandersson (Oct 29 2026) are given in the entry as
proved, with a reference; they are not conjectures.

Conventions:
* A(i,j) is defined by the name of the entry: the sum, over all pairs (X, Y) of multi-indices of
  length j (functions Fin j -> ℕ) with |X| <= i and |Y| <= i, of the product over the j positions
  of 1 + X(k) + Y(k). The index set `idx i j` is the finite set of all X : Fin j -> ℕ with
  entries in 0..i whose sum is at most i (every multi-index with |X| <= i has entries <= i).
  For j = 0 there is one empty multi-index and the empty product is 1, so A(i,0) = 1.
* Column j is the sequence i -> A(i,j), i >= 0, and its g.f. is Sum_{i>=0} A(i,j) x^i (this
  reading is the one the entry itself spells out in the 2026 formula block). The parsing of
  the conjectured expression is (Sum_{k=0..2j} binomial(2j,k)^2 x^k) / (1-x)^(3j+1).
* The g.f. identity is stated as an identity of formal power series over ℚ without division:
  (Sum_i A(i,j) X^i) * (1 - X)^(3j+1) = Sum_{k=0..2j} binomial(2j,k)^2 X^k,
  which is equivalent to the quotient form since (1 - X)^(3j+1) is invertible.

Numerical check: a Python copy of the definition, read by antidiagonals
(A(0,n), A(1,n-1), ..., A(n,0) for n = 0, 1, ...), gives
1, 1, 1, 1, 8, 1, 1, 23, 27, 1, 1, 46, 176, 64, 1, 1, 77, 640, 800, 125, 1, 1, 116, 1707, 4850,
2675, 216, 1, 1, 163, 3761, 19607, 25235, 7301, 343, 1; compared with DATA: identical for the
first 36 terms (antidiagonals 0..7). The coefficient form of the claim,
A(i,j) = Sum_{k=0..2j} binomial(2j,k)^2 binomial(i+3j-k,3j), was checked against the brute force
definition for i + j <= 7 and reproduces all 55 DATA terms of the entry.
-/

namespace OMA.S_oeis_a358628

/-- The multi-indices X of length j with |X| = X(1) + ... + X(j) at most i. -/
def idx (i j : ℕ) : Finset (Fin j → ℕ) :=
  (Fintype.piFinset fun _ : Fin j => Finset.range (i + 1)).filter fun X => ∑ k, X k ≤ i

/-- A358628: A(i,j) is the sum over multi-indices X, Y of length j with |X| ≤ i and |Y| ≤ i of
the product of 1 + X(k) + Y(k) over the j positions. -/
def A (i j : ℕ) : ℕ := ∑ X ∈ idx i j, ∑ Y ∈ idx i j, ∏ k, (1 + X k + Y k)

/-- The conjectured g.f. of column j: (Sum_k binomial(2j,k)^2 x^k) / (1-x)^(3j+1). -/
theorem main : ∀ j : ℕ,
    PowerSeries.mk (fun i => (A i j : ℚ)) * (1 - (PowerSeries.X : PowerSeries ℚ)) ^ (3 * j + 1) =
      ∑ k ∈ Finset.range (2 * j + 1), ((2 * j).choose k : PowerSeries ℚ) ^ 2 * PowerSeries.X ^ k := by
  sorry

end OMA.S_oeis_a358628
