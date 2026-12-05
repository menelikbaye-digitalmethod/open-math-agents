import Mathlib

/-!
# A001083: length of one version of the Kolakoski sequence at the n-th growth stage

Source: https://oeis.org/A001083

Terms (offset 1): 1, 2, 2, 3, 5, 7, 10, 15, 23, 34, 50, 75, 113, 170, 255, ... .
The entry gives the precise rule a(n) = A054353(a(n-1)) for n > 3 (Jon Maiga), where A054353 is
the sequence of partial sums of the Kolakoski sequence A000002 = 1, 2, 2, 1, 1, 2, 1, 2, 2, ... .

Conjecture (Benoit Cloitre, Jun 01 2004): a(n) is asymptotic to c*(3/2)^n where c = 0.5819... .

Reading of the source:
* The Kolakoski sequence is characterized as in A000002 (0-indexed `K`): every term is 1 or 2,
  `K 0 = 1`, and the k-th run has length `K k` and consists of 1s for even k and 2s for odd k.
* A054353(m) = K(1) + ... + K(m) in the entry's 1-indexing, that is `S K m` = sum of the first m
  terms. With a(1) = 1, a(2) = 2, a(3) = 2 and a(n) = S(a(n-1)) for n > 3 this reproduces the data.
  `a K 0 = 0` is a placeholder outside the offset; it does not affect the limit.
* The conjecture is read as: a(n) / (3/2)^n converges to a constant c, and c = 0.5819... is read as
  0.5819 <= c <= 0.5820 (the stated digits; numerically a(n)/(3/2)^n is about 0.58196 for n near 40).
-/

namespace OMA.S_oeis_a001083

/-- The Kolakoski sequence A000002, 0-indexed: values in {1, 2}, `K 0 = 1`, and the k-th run has
length `K k` and value 1 (k even) or 2 (k odd). -/
def IsKolakoski (K : ℕ → ℕ) : Prop :=
  (∀ n : ℕ, K n = 1 ∨ K n = 2) ∧
  K 0 = 1 ∧
  ∀ k j : ℕ, j < K k →
    K ((∑ i ∈ Finset.range k, K i) + j) = if k % 2 = 0 then 1 else 2

/-- A054353(m): the sum of the first `m` terms of the Kolakoski sequence. -/
def S (K : ℕ → ℕ) (m : ℕ) : ℕ := ∑ i ∈ Finset.range m, K i

/-- A001083 (offset 1): a(1) = 1, a(2) = 2, a(3) = 2, a(n) = A054353(a(n-1)) for n > 3. -/
def a (K : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 2
  | (n + 4) => S K (a K (n + 3))

/-- a(n) ~ c * (3/2)^n with c = 0.5819... . -/
theorem main : ∀ K : ℕ → ℕ, IsKolakoski K →
    ∃ c : ℝ, 0.5819 ≤ c ∧ c ≤ 0.5820 ∧
      Filter.Tendsto (fun n : ℕ => (a K n : ℝ) / (3 / 2 : ℝ) ^ n) Filter.atTop (nhds c) := by
  sorry

end OMA.S_oeis_a001083
