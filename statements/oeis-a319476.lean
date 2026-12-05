import Mathlib

/-!
# A319476: Minimum number of distinct distances between n non-attacking rooks

Source: https://oeis.org/A319476
-- Credit: @julianibarz

Statement:
a(n) is the minimum number of distinct distances between n non-attacking rooks on an
n X n chessboard. Conjecture (Peter Kagey, Nov 02 2018): a(n^2) = A047800(n-1) - 1,
where A047800(m) is the number of different values of i^2 + j^2 for i, j in [0, m].

Conventions:
- Offset 1 for A319476; offset 0 for A047800. The conjecture is stated for all n ≥ 1
  (so that n - 1 ≥ 0 and n^2 ≥ 1 lie in the respective domains).
- n non-attacking rooks on an n X n board are exactly a permutation σ of Fin n: the rook
  in column i sits in row σ i. The distances are Euclidean distances between the rook
  centres; two distances are equal iff their squares are, so we count the distinct values
  of (i - j)^2 + (σ i - σ j)^2 over ordered pairs i ≠ j (ordered vs unordered pairs give
  the same set). For n = 1 there are no pairs, so a(1) = 0, matching the OEIS data.
- a n is the minimum of this count over all permutations σ.
- A047800 is restated here as b, its OEIS definition. Since b m ≥ 1 (the value 0 always
  occurs), the natural-number subtraction b (n - 1) - 1 does not truncate.
-/

namespace OMA.S_oeis_a319476

/-- Squared distances between distinct rooks of the placement given by `σ`. -/
def dists (n : ℕ) (σ : Equiv.Perm (Fin n)) : Finset ℤ :=
  ((Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => p.1 ≠ p.2)).image
    fun p => ((p.1 : ℤ) - (p.2 : ℤ)) ^ 2 + (((σ p.1 : Fin n) : ℤ) - ((σ p.2 : Fin n) : ℤ)) ^ 2

/-- A319476: minimum number of distinct distances between `n` non-attacking rooks
on an `n × n` board. -/
def a (n : ℕ) : ℕ :=
  (Finset.univ.image fun σ : Equiv.Perm (Fin n) => (dists n σ).card).min'
    (Finset.image_nonempty.mpr Finset.univ_nonempty)

/-- A047800: number of different values of `i ^ 2 + j ^ 2` for `i, j ∈ [0, m]`. -/
def b (m : ℕ) : ℕ :=
  ((Finset.range (m + 1) ×ˢ Finset.range (m + 1)).image fun p => p.1 ^ 2 + p.2 ^ 2).card

theorem main : ∀ n : ℕ, 1 ≤ n → a (n ^ 2) = b (n - 1) - 1 := by
  sorry

end OMA.S_oeis_a319476
