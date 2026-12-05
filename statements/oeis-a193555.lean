import Mathlib

/-!
# OEIS A193555: smallest enclosing circles of integer points with distinct distances

Source: https://oeis.org/A193555
Credit: Sudharsan Rajendiran

A193555(n) / A193556(n) is the squared radius of the smallest circle enclosing `n` points with
integer coordinates whose mutual distances are all distinct, the points being arranged so that this
radius is minimal (Al Zimmermann's Point Packing contest, 2009). The entry lists the values for
`2 ≤ n ≤ 16` and gives the conjectured next terms `19720/121` (for `n = 17`) and `5002/25`
(for `n = 18`). We state these two conjectured values.

Conventions: a configuration is `S : Finset (ℤ × ℤ)` with `S.card = n` whose `n(n-1)/2` squared
mutual distances are pairwise distinct (equal squared distance forces the same unordered pair).
The squared radius of the smallest enclosing circle of `S` is the infimum of the `r : ℝ` for which
some centre `c ∈ ℝ × ℝ` has all points of `S` within squared distance `r`; the sequence value is the
infimum of this over all admissible configurations. A brute-force check of this definition gives
`1/4, 5/4, 5/2, 5` for `n = 2, 3, 4, 5`, matching the data.
-/

namespace OMA.S_oeis_a193555

/-- Squared Euclidean distance between two integer points. -/
def sqDist (p q : ℤ × ℤ) : ℤ := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- All mutual distances of the points of `S` are distinct. -/
def DistinctDists (S : Finset (ℤ × ℤ)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ p' ∈ S, ∀ q' ∈ S, p ≠ q → p' ≠ q' → sqDist p q = sqDist p' q' →
    (p = p' ∧ q = q') ∨ (p = q' ∧ q = p')

/-- The squared radius of the smallest circle enclosing `S`. -/
noncomputable def encR2 (S : Finset (ℤ × ℤ)) : ℝ :=
  sInf {r : ℝ | ∃ c : ℝ × ℝ, ∀ p ∈ S, ((p.1 : ℝ) - c.1) ^ 2 + ((p.2 : ℝ) - c.2) ^ 2 ≤ r}

/-- A193555(n)/A193556(n): the least squared enclosing radius of `n` integer points with
distinct mutual distances. -/
noncomputable def minR2 (n : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ S : Finset (ℤ × ℤ), S.card = n ∧ DistinctDists S ∧ encR2 S = r}

theorem main : minR2 17 = 19720 / 121 ∧ minR2 18 = 5002 / 25 := by
  sorry

end OMA.S_oeis_a193555
