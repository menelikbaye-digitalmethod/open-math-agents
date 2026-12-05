import Mathlib

/-!
# A modified Pascal triangle using square-free parts

Source: https://mathoverflow.net/questions/326138
Credit: @MBMMurad

Start from an n-tuple of natural numbers as one row; each next row is one entry longer, and each of
its entries is the sum of the square-free parts of the (one or two) entries directly above it, as in
Pascal's triangle. The asker conjectures, from numerical evidence: "for any n-tuple, there exists a
natural m such that all entries in the modified triangle are less than m". We state this conjecture.
An answer reports evidence that the entries are unbounded.

Conventions: the square-free part of n ≥ 1 is n divided by the largest square dividing it (so 28 ↦ 7
and 49 ↦ 1, as the asker's example triangle requires; this is not the radical). Seeds are nonempty
lists of positive integers; row 0 is the seed. The asker's example with seed (7) is reproduced by the
sanity checks: 7; 7,7; 7,14,7; ...; 7,21,15,2,15,21,7; 7,28,36,17,17,36,28,7.
-/

namespace OMA.S_mo_326138

/-- The square-free part of `n`: `n` divided by the largest square dividing it. -/
def sqfPart (n : ℕ) : ℕ :=
  n / (Nat.findGreatest (fun d => d * d ∣ n) n) ^ 2

/-- The next row: each entry is the sum of the square-free parts of the entries above it
(a missing neighbour at either end contributes 0). -/
def nextRow (xs : List ℕ) : List ℕ :=
  let s := xs.map sqfPart
  List.zipWith (fun a b => a + b) (0 :: s) (s ++ [0])

/-- Row `r` of the triangle grown from `seed` (row 0 is the seed). -/
def row (seed : List ℕ) : ℕ → List ℕ
  | 0 => seed
  | r + 1 => nextRow (row seed r)

/-- Every triangle grown from a nonempty tuple of positive integers has bounded entries. -/
theorem main : ∀ seed : List ℕ, seed ≠ [] → (∀ x ∈ seed, 0 < x) →
    ∃ m : ℕ, ∀ r : ℕ, ∀ x ∈ row seed r, x < m := by
  sorry

end OMA.S_mo_326138
