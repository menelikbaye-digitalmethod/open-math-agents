import Mathlib

/-!
# A123710: Indices k such that 4 = A123709(k) = number of nonzero terms in row k of triangle A123706.

Source: https://oeis.org/A123710
Credit: @xor2k

M. F. Hasler (Feb 12 2012), in the formula section of A123710:
  a(n) = A025475(n) for n>2 (conjectured).
This is the complete conjecture of the entry and it is stated literally, with the offsets of the
two entries (both have offset 1). The comment of the entry (Except for a(2)=6, these are proper
prime powers) is the same claim in words and is not stated separately.

Conventions:
* A010766 is the triangle floor(n/k), 1 ≤ k ≤ n. `M n` is its leading n-by-n block, with the
  zero-based indices i, j of `Fin n` standing for the row i+1 and the column j+1, as a matrix of
  rationals. The entry floor(n/k) is 0 above the diagonal and 1 on the diagonal, so the triangle
  is lower unitriangular.
* A123706 is the matrix inverse of the triangle A010766. The inverse of a lower unitriangular
  infinite matrix is lower unitriangular and its row n is the last row of the inverse of the
  leading n-by-n block; this is also how the PARI programs of A123706 and A123709 compute it,
  (matrix(n, n, r, c, r\c)^-1)[n,]. `T n k` is the entry in row n and column k (1 ≤ k ≤ n) of
  A123706, taken from Mathlib's matrix inverse of `M n`, and 0 outside the triangle.
* `A123709 n` is the number of nonzero terms in row n of A123706 (the number of k in 1..n with
  T n k ≠ 0).
* A123710 is the list of the indices k with A123709(k) = 4 in increasing order, offset 1: a(n) is
  `Nat.nth (fun k => A123709 k = 4) (n - 1)`, the (n-1)-th such index counted from 0.
* A025475 is: 1 and the prime powers p^m where m ≥ 2, in increasing order, offset 1:
  `A025475 n` is `Nat.nth` of that property at n - 1.
* The claim is a(n) = A025475(n) for every n > 2.

Numerical check: a Python copy of the definitions (exact inverse of the n-by-n block) reproduces
the DATA of A010766 (91 terms), of A123706 (113 terms), of A123709 (76 terms) and the first 20
terms of A123710: 4, 6, 8, 9, 16, 25, 27, 32, 49, 64, 81, 121, 125, 128, 169, 243, 256, 289, 343,
361 (compared with DATA: identical for the first 20 terms; with the closed formula of the entry
A123706 for the rows, identical for all 52 terms of the DATA). The copy of A025475 gives 1, 4, 8,
9, 16, 25, 27, 32, 49, 64, 81, 121, 125, 128, 169, 243, 256, 289, 343, 361, identical with the
DATA of A025475 for all 51 terms. The two lists differ at n = 1, 2 (4, 6 against 1, 4) and agree
from n = 3 on in the range of the DATA.
-/

namespace OMA.S_oeis_a123710

/-- The leading n-by-n block of the triangle A010766, floor(row/column) with rows and columns
numbered from 1. -/
def M (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => ((((i : ℕ) + 1) / ((j : ℕ) + 1) : ℕ) : ℚ)

/-- A123706: the entry in row n, column k (1 ≤ k ≤ n) of the matrix inverse of A010766. -/
noncomputable def T (n k : ℕ) : ℚ :=
  if h : 1 ≤ k ∧ k ≤ n then (M n)⁻¹ ⟨n - 1, by omega⟩ ⟨k - 1, by omega⟩ else 0

/-- A123709: the number of nonzero terms in row n of A123706. -/
noncomputable def A123709 (n : ℕ) : ℕ := ((Finset.Icc 1 n).filter (fun k => T n k ≠ 0)).card

/-- A123710 (offset 1): the n-th index k with A123709(k) = 4, in increasing order. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun k => A123709 k = 4) (n - 1)

/-- A025475 (offset 1): 1 and the prime powers p^m with m ≥ 2, in increasing order. -/
noncomputable def A025475 (n : ℕ) : ℕ :=
  Nat.nth (fun k => k = 1 ∨ ∃ p m : ℕ, p.Prime ∧ 2 ≤ m ∧ k = p ^ m) (n - 1)

/-- Hasler's conjecture: a(n) = A025475(n) for n > 2. -/
theorem main : ∀ n : ℕ, 2 < n → a n = A025475 n := by
  sorry

end OMA.S_oeis_a123710
