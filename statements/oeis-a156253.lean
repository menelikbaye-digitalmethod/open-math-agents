import Mathlib

/-!
# Maiga's nested recurrence for A156253

Source: https://oeis.org/A156253
Conjecture: Jon Maiga (Dec 09 2021)

The Kolakoski sequence A000002 = 1, 2, 2, 1, 1, 2, 1, 2, 2, 1, ... consists of 1's and 2's,
starts with 1, and its k-th term is the length of its k-th run. A054353(k) = K(1) + ... + K(k)
are its partial sums, and A156253(n) is the least k with A054353(k) >= n, the number of the run
containing position n. Maiga's conjecture: a(n) = (a(a(n-1)) mod 2) + a(n-2) + 1.
(The entry's other conjecture, a(n) ~ 2n/3, is not stated here.)

`IsKolakoski K` says that `K`, indexed from 1, takes values in {1, 2} and that, for every
`k ≥ 1`, the positions `S K (k-1) + 1, ..., S K k` form the k-th run and carry the value 1 when
`k` is odd and 2 when `k` is even: this characterizes the Kolakoski sequence. The statement
asserts that such a sequence exists and that, for any such `K` and its run numbers `a`, the
recurrence holds for `n ≥ 3`. It follows the Apache-2.0 formalization of Linus Talacko
(github.com/linustalacko/small-true-things, `SmallTrueThings/A156253.lean`).
-/

namespace OMA.S_oeis_a156253

open Finset

/-- A054353 for a sequence `K` indexed from 1: `S K k = K 1 + ⋯ + K k`. -/
def S (K : ℕ → ℕ) (k : ℕ) : ℕ := ∑ i ∈ Icc 1 k, K i

/-- `K`, indexed from 1, is the Kolakoski sequence: its terms are 1 or 2, and the k-th run,
at positions `S K (k-1) + 1, …, S K k`, is made of 1's when `k` is odd and 2's when `k` is
even. -/
def IsKolakoski (K : ℕ → ℕ) : Prop :=
  (∀ p, 1 ≤ p → K p = 1 ∨ K p = 2) ∧
    ∀ k p, 1 ≤ k → S K (k - 1) < p → p ≤ S K k → K p = if k % 2 = 1 then 1 else 2

/-- **Maiga's conjecture**: a Kolakoski sequence exists, and for every Kolakoski sequence `K`
and its run numbers `a(n) = min {k | n ≤ S K k}`, `a(n) = (a(a(n-1)) mod 2) + a(n-2) + 1`
for `n ≥ 3`. -/
theorem main :
    (∃ K : ℕ → ℕ, IsKolakoski K) ∧
      ∀ K a : ℕ → ℕ, IsKolakoski K → (∀ n, 1 ≤ n → IsLeast {k | n ≤ S K k} (a n)) →
        ∀ n, 3 ≤ n → a n = a (a (n - 1)) % 2 + a (n - 2) + 1 := by
  sorry

end OMA.S_oeis_a156253
