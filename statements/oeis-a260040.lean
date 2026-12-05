import Mathlib

/-!
# A260040: twin-tree-rooted maps by size of the root bond, two conjectured diagonals

Source: https://oeis.org/A260040
Credit: @kristianstoyl

NAME: Triangle read by rows giving numbers H(n,k), number of classes of twin-tree-rooted maps with
n edges whose root bond contains k edges. Offset 1.
Data (rows n = 1..5): 1; 8, 1; 72, 15, 1; 720, 190, 24, 1; 7780, 2345, 415, 35, 1; ...

The conjectures stated here, from the FORMULA section of the entry (R. J. Mathar, Jul 22 2015):

  "Conjecture: T(n,n-2) = A005563(n) = 8, 15, 24,.... for n>=2."
  "Conjecture: T(n,n-3)= (n+1)*n*(5*n^2+7*n+6)/12 = 72, 190,.... for n>=3."

Both are stated, as a conjunction.

Conventions.
* Rows n >= 1 and columns 0 <= k < n, as in the formula line of the entry
  "(k+1)*T(n,k) = A260039(n,k), n>=1, 0<=k<n. [Mullin Eq. (7.1)]" (with this indexing the DATA rows
  are T(n,0), ..., T(n,n-1), and the quoted values 8, 15, 24 and 72, 190 are T(n,n-2) and T(n,n-3)).
* The entry refers to Mullin (1967) for the definition and gives no formula in the NAME. The
  definition used here is that formula line, T(n,k) = A260039(n,k)/(k+1), with A260039 defined as in
  the merged statement of A260039 in this repository, i.e. by the Maple program of that entry
  (Mullin's equations (64) and (65)):
    b(k,u) = (k+1)*(2u+k)!*(2u+k+2)! / (u!*(u+k+2)!*(u+k+1)!*(u+1)!),
    A260039(n,k) = n * Sum_{u=0..n-k-1} b(k,u)*b(k,n-k-1-u).
  All quotients are computed in ℚ, so no truncation occurs.
* A005563(n) = n*(n+2).
* For n >= 2 (resp. n >= 3) the natural subtraction n - 2 (resp. n - 3) is exact.

Data check: `T n k` reproduces the 15 DATA terms of rows 1..5 listed above.
-/

namespace OMA.S_oeis_a260040

/-- Mullin's numbers (Eq. (64) in the Maple program of A260039):
`b(k,u) = (k+1)*(2u+k)!*(2u+k+2)! / (u!*(u+k+2)!*(u+k+1)!*(u+1)!)`. -/
def b (k u : ℕ) : ℚ :=
  ((k + 1 : ℕ) : ℚ) * ((2 * u + k).factorial : ℚ) * ((2 * u + k + 2).factorial : ℚ) /
    ((u.factorial : ℚ) * ((u + k + 2).factorial : ℚ) * ((u + k + 1).factorial : ℚ) *
      ((u + 1).factorial : ℚ))

/-- A260039: `n * Sum_{u=0..n-k-1} b(k,u)*b(k,n-k-1-u)` for `n ≥ 1`, `0 ≤ k < n`. -/
def A260039 (n k : ℕ) : ℚ :=
  (n : ℚ) * ∑ u ∈ Finset.range (n - k), b k u * b k (n - k - 1 - u)

/-- A260040: `T(n,k) = A260039(n,k)/(k+1)` for `n ≥ 1`, `0 ≤ k < n` (Mullin Eq. (7.1)). -/
def T (n k : ℕ) : ℚ := A260039 n k / ((k : ℚ) + 1)

/-- Mathar's two conjectures: `T(n,n-2) = A005563(n) = n(n+2)` for `n ≥ 2`, and
`T(n,n-3) = (n+1) n (5n^2+7n+6)/12` for `n ≥ 3`. -/
theorem main :
    (∀ n : ℕ, 2 ≤ n → T n (n - 2) = (n : ℚ) * ((n : ℚ) + 2)) ∧
    (∀ n : ℕ, 3 ≤ n →
      T n (n - 3) = ((n : ℚ) + 1) * (n : ℚ) * (5 * (n : ℚ) ^ 2 + 7 * (n : ℚ) + 6) / 12) := by
  sorry

end OMA.S_oeis_a260040
