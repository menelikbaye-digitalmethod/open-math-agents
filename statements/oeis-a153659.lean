import Mathlib

/-!
# A153659: Triangle read by rows. A074206 interleaved with k-1 zeros in the k-th column.

Source: https://oeis.org/A153659
Credit: @timlantin

Comment in the entry (Mats Granvik, Dec 30 2008): By moving the term in the lower right corner
to the upper right corner and then calculating the determinant one gets the sequence
1,-1,-1,-1,-1,-1,-1,-1,... The contributing permutation matrices have the same signs as the
contributing permutation matrices in the Möbius function determinant. It is conjectured that
their number is A074206.

Reading of the source:
* `A074206 n` is the number of ordered factorizations of n (Kalmár): a(0) = 0, a(1) = 1 and
  a(n) = sum of a(d) over the divisors d of n with d < n (formula of Clark Kimberling in A074206).
* The triangle is `T n k = A074206 (n / k)` if k divides n and 0 otherwise, for n, k >= 1
  (the Excel program of the entry; column k is A074206 interleaved with k-1 zeros).
* For n >= 1 the matrix is the n x n upper left block of the triangle (zero above the diagonal),
  and `moved n` is that matrix after the term in the lower right corner, T(n,n) = 1, is moved to
  the upper right corner: position (1,n) receives T(n,n) and position (n,n) becomes 0. For n = 1
  the two corners are the same position and the matrix is unchanged, which agrees with the first
  term 1 of the determinant sequence 1,-1,-1,... quoted in the entry. Rows and columns are indexed
  by `Fin n`, so the index i stands for the row or column number i + 1.
* A permutation matrix is contributing when its term in the Leibniz expansion of the determinant
  is nonzero, that is, when the permutation sigma satisfies moved(i, sigma(i)) ≠ 0 for every
  row i. Reading the permutation matrix by columns instead replaces sigma by its inverse and
  does not change the number.
* The conjecture: for every n >= 1 the number of contributing permutations is A074206(n).
* Checked by brute force for n = 1, ..., 9: the counts are 1, 1, 1, 2, 1, 3, 1, 4, 2.
-/

namespace OMA.S_oeis_a153659

/-- A074206: number of ordered factorizations of n; a(0) = 0, a(1) = 1 and
a(n) = sum of a(d) over the proper divisors d of n. -/
def A074206 (n : ℕ) : ℕ :=
  if n = 1 then 1 else ∑ d ∈ n.properDivisors.attach, A074206 d.1
termination_by n
decreasing_by exact (Nat.mem_properDivisors.mp d.2).2

/-- The triangle A153659, rows and columns numbered from 1. -/
def T (n k : ℕ) : ℕ := if k ∣ n then A074206 (n / k) else 0

/-- The n x n block of the triangle after moving the term in the lower right corner to the
upper right corner. -/
def moved (n : ℕ) : Matrix (Fin n) (Fin n) ℕ := fun i j =>
  if i.val + 1 = 1 ∧ j.val + 1 = n then T n n
  else if i.val + 1 = n ∧ j.val + 1 = n then 0
  else T (i.val + 1) (j.val + 1)

theorem main : ∀ n : ℕ, 1 ≤ n →
    Fintype.card {σ : Equiv.Perm (Fin n) // ∀ i, moved n i (σ i) ≠ 0} = A074206 n := by
  sorry

end OMA.S_oeis_a153659
