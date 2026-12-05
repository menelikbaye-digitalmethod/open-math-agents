import Mathlib

/-!
# Numerical ranges of cyclic shift matrices

Source: https://arxiv.org/abs/2304.06050
Credit: @faddat

Conjecture 1.1 of the paper: Suppose that n >= 2, that
0 <= a_1 <= ... <= a_n, and let A = S(a_1, a_3, a_5, ..., a_6, a_4, a_2). Then
W(A_sigma) ⊆ W(A) for any permutation sigma in S_n.

Definitions from the paper.

* The numerical range of a complex n x n matrix A is W(A) = { x^* A x : x in C^n, x^* x = 1 }
  (`numRange`).
* The cyclic shift matrix S(a_1, ..., a_n) = sum_{j<n} a_j E_{j,j+1} + a_n E_{n,1} has entry
  a_j in position (j, j+1), indices taken cyclically, and zeros elsewhere (`shift`, with
  zero-based indices: row i has the entry a_i in column (i+1) mod n).
* A_sigma is the cyclic shift matrix whose weights are obtained from those of A by a
  permutation of the entries; as sigma ranges over all permutations these are exactly the
  matrices S(a_{sigma(1)}, ..., a_{sigma(n)}), i.e. `shift (a ∘ σ)`.
* The pattern (a_1, a_3, a_5, ..., a_6, a_4, a_2) lists the odd-indexed weights in increasing
  order of index followed by the even-indexed weights in decreasing order of index. With
  zero-based positions i and zero-based indices this is `pat n`: position i carries index
  2 i if 2 i < n, and index 2 (n - 1 - i) + 1 otherwise (e.g. n = 5: 0, 2, 4, 3, 1 and
  n = 6: 0, 2, 4, 5, 3, 1).

Sanity check: using W(B) ⊆ W(A) iff the largest eigenvalue of Re(e^{it} B) is at most that
of Re(e^{it} A) for all t (Proposition 2.1 of the paper), a numerical experiment with random
weights for n = 2, ..., 7 found no violation for the pattern `pat n`, while a different
arrangement (the sorted one) is violated for n = 5.
-/

namespace OMA.S_arxiv_2304_06050

/-- The cyclic shift matrix S(a_0, ..., a_{n-1}): entry `a i` in position `(i, i+1 mod n)`. -/
def shift {n : ℕ} (a : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if (j : ℕ) = ((i : ℕ) + 1) % n then (a i : ℂ) else 0

/-- The numerical range W(A) = { x^* A x : x^* x = 1 }. -/
def numRange {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Set ℂ :=
  {z | ∃ x : Fin n → ℂ, dotProduct (star x) x = 1 ∧ z = dotProduct (star x) (A.mulVec x)}

/-- The arrangement 1, 3, 5, ..., 6, 4, 2 (zero-based: 0, 2, 4, ..., 5, 3, 1). -/
def pat (n : ℕ) (i : Fin n) : Fin n :=
  if h : 2 * (i : ℕ) < n then ⟨2 * (i : ℕ), h⟩
  else ⟨2 * (n - 1 - (i : ℕ)) + 1, by have := i.isLt; omega⟩

/-- Among all arrangements of nonnegative weights on a cyclic shift matrix, the arrangement
a_1, a_3, a_5, ..., a_6, a_4, a_2 has the largest numerical range. -/
theorem main :
    ∀ (n : ℕ) (hn : 2 ≤ n) (a : Fin n → ℝ) (h0 : ∀ i, 0 ≤ a i) (hmono : Monotone a) (σ : Equiv.Perm (Fin n)),
   
    numRange (shift (a ∘ σ)) ⊆ numRange (shift (a ∘ pat n)) := by
  sorry

end OMA.S_arxiv_2304_06050
