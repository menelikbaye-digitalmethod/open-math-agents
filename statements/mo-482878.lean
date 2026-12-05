import Mathlib

/-!
# Formula for sum involving products of (symplectic) Schur functions

Source: https://mathoverflow.net/questions/482878
Credit: @zarnab222-dev

This states the cases 1 <= n <= 4 and 1 <= k <= 4 of the identity the question observes experimentally:
sum over partitions lambda inside the box (k)^n of dim S_{lambda^t}(C^k) * dim S_[lambda](C^(2n))
equals 2^(n(k-1)) * prod_{1 <= i <= j <= n} (k+i+j)/(i+j-1).
A partition inside (k)^n is a nonincreasing list of n entries in [0, k]; lambda^t is its conjugate, a list of
k column lengths. dim S_mu(C^k) is given by the hook-content formula, and dim S_[lambda](C^(2n)) is the dimension
of the irreducible Sp(2n) representation with highest weight lambda, given by the Weyl dimension formula of
type C_n (rho = (n, n-1, ..., 1)). All quantities are computed in the rationals; rows and columns are 0-indexed.
-/

namespace OMA.S_mo_482878

/-- Nonincreasing lists of length `n` with entries at most `b`. -/
def boxPartitions : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | n + 1, b => (List.range (b + 1)).flatMap fun a => (boxPartitions n a).map (a :: ·)

/-- Length of column `j` (0-indexed) of the Young diagram of `μ`. -/
def col (μ : List ℕ) (j : ℕ) : ℕ := (μ.filter (fun x => j < x)).length

/-- The conjugate partition, as the list of its first `k` column lengths. -/
def conjugate (k : ℕ) (μ : List ℕ) : List ℕ := (List.range k).map (col μ)

/-- Hook-content formula for the dimension of the Schur functor `S_μ(C^k)`:
the product over cells `(i, j)` of `(k + j - i) / hook(i, j)`. -/
def glDim (k : ℕ) (μ : List ℕ) : ℚ :=
  ∏ i ∈ Finset.range μ.length, ∏ j ∈ Finset.range (μ.getD i 0),
    ((k : ℚ) + j - i) / ((μ.getD i 0 : ℚ) - j + col μ j - i - 1)

/-- Weyl dimension formula for `Sp(2n)` at highest weight `lam` (a list of `n` parts), with
`l i = lam_i + n - i` and `m i = n - i` (0-indexed); the positive roots are `e_i - e_j`, `e_i + e_j`
for `i < j` and `2 e_i`. -/
def spDim (n : ℕ) (lam : List ℕ) : ℚ :=
  (∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ioo i n,
      (((lam.getD i 0 : ℚ) + n - i - ((lam.getD j 0 : ℚ) + n - j)) *
        ((lam.getD i 0 : ℚ) + n - i + ((lam.getD j 0 : ℚ) + n - j))) /
      (((n : ℚ) - i - ((n : ℚ) - j)) * ((n : ℚ) - i + ((n : ℚ) - j)))) *
    ∏ i ∈ Finset.range n, ((lam.getD i 0 : ℚ) + n - i) / ((n : ℚ) - i)

theorem main : ∀ n ∈ Finset.Icc 1 4, ∀ k ∈ Finset.Icc 1 4,
    ((boxPartitions n k).map fun lam => glDim k (conjugate k lam) * spDim n lam).sum =
      (2 : ℚ) ^ (n * (k - 1)) * ∏ i ∈ Finset.Icc 1 n, ∏ j ∈ Finset.Icc i n,
        ((k : ℚ) + i + j) / ((i : ℚ) + j - 1) := by
  sorry

end OMA.S_mo_482878
