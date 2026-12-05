import Mathlib

/-!
# A116861: partitions of n by the sum of their distinct parts

Source: https://oeis.org/A116861
Triangle read by rows: T(n,k) is the number of partitions of n such that the sum of the
parts, counted without multiplicities, is equal to k (n>=1, k>=1).

Conjecture (from the entry, George Beck, Oct 26 2019): "Reverse the rows of the table to
get an infinite lower-triangular matrix b with 1's on the main diagonal. The third diagonal
of the inverse of b is minus A137719."
The entry also contains a proof sketch of this claim.

Formalization notes.
* `T n k` counts the Mathlib partitions `p` of `n` whose set of distinct parts
  `p.parts.toFinset` has sum `k`; this is the %N line.
* Row n of the triangle is T(n,1), ..., T(n,n). Reversing it gives row n of b, so with
  1-based indices b[n][j] = T(n, n+1-j) for 1 <= j <= n and b[n][j] = 0 for j > n.
  The diagonal is b[n][n] = T(n,1) = 1.
* The third diagonal of a lower-triangular matrix c is the sequence c[i+2][i], i >= 1.
  The entry's proof identifies b[i+2][i] = T(i+2,3) with A137719(i) for i >= 1, so the
  claim is (b^-1)[i+2][i] = -A137719(i) for every i >= 1.
* The inverse of an infinite lower unitriangular matrix restricts on every upper-left
  m x m block to the inverse of that block. So `B m` is the m x m upper-left block of b,
  with 0-based indices (row r, column s stands for b[r+1][s+1]), and the statement asks,
  for every m and every 1 <= i with i + 2 <= m, that the entry of `(B m)⁻¹` at 1-based
  position (i+2, i), i.e. 0-based (i+1, i-1), is -A137719(i). The matrix is over ℤ.
* A137719 (offset 0, data 0,2,1,2,3,3,3,5,4,5,6,...) is given by its initial terms
  a(0..5) = 0,2,1,2,3,3 and the recurrence a(n) = 3 + a(n-6) stated in that entry
  (R. J. Mathar), which matches its name: the pattern [3n,3n,3n,3n+2,3n+1,3n+2].
-/

namespace OMA.S_oeis_a116861

/-- A116861 T(n,k): partitions of n whose distinct parts sum to k. -/
def T (n k : ℕ) : ℕ :=
  ((Finset.univ : Finset (Nat.Partition n)).filter
    (fun p => p.parts.toFinset.sum id = k)).card

/-- A137719, offset 0. -/
def A137719 : ℕ → ℤ
  | 0 => 0
  | 1 => 2
  | 2 => 1
  | 3 => 2
  | 4 => 3
  | 5 => 3
  | n + 6 => A137719 n + 3

/-- The upper-left m x m block of b (0-based): entry (r, s) is b[r+1][s+1] = T(r+1, r+1-s)
for s <= r, and 0 above the diagonal. -/
def B (m : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  fun r s => if s.val ≤ r.val then (T (r.val + 1) (r.val + 1 - s.val) : ℤ) else 0

theorem main : ∀ (m i : ℕ) (h : i + 2 ≤ m), 1 ≤ i →
    (B m)⁻¹ ⟨i + 1, by omega⟩ ⟨i - 1, by omega⟩ = -A137719 i := by
  sorry

end OMA.S_oeis_a116861
