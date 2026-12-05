/-
OEIS A362866:
Numbers k with the property that the parts of the symmetric representation of sigma(k)
are two octagons.
Offset: 1,1.
Data: 10, 14, 22, 26, 34, 38, 46, 58, 62, 74, 82, 86, 94, 106, 118, 122, 134, 142, 146, ...

Conjectures (Omar E. Pol, Aug 15 2023; proved by Hartmut F. W. Hoft, Aug 22 2023):
- Conjecture 1: The octagons are S-shaped and they have width 1.
- Conjecture 2: This sequence is also the primes doubled (or even semiprimes) >= 10 (Cf. A100484),
  i.e., {2 * p : p > 3 prime}.
-/

import Mathlib

namespace OMA.S_oeis_a362866

/-- Row length `floor((sqrt(8*n + 1) - 1) / 2)` of triangles A237048 and A249223
(the largest `k` such that `k * (k + 1) / 2 ≤ n`). -/
def rowLen (n : ℕ) : ℕ :=
  (Nat.sqrt (8 * n + 1) - 1) / 2

/-- Triangle A237048: `T237048 n k = 1` if `1 ≤ k`, `k * (k + 1) / 2 ≤ n`, and `n` is a sum
of `k` consecutive positive integers (i.e. `k ∣ (n - k * (k - 1) / 2)`), and `0` otherwise. -/
def T237048 (n k : ℕ) : ℕ :=
  if 1 ≤ k ∧ k * (k + 1) / 2 ≤ n ∧ k ∣ (n - k * (k - 1) / 2) then 1 else 0

/-- Triangle A249223: width of the `k`-th diagonal slice of the symmetric representation of
`sigma(n)`, given by the alternating partial sum `∑_{j=1}^k (-1)^(j - 1) * T237048 n j`. -/
def width249223 (n k : ℕ) : ℤ :=
  ∑ j ∈ Finset.Icc 1 k, (if j % 2 = 1 then (1 : ℤ) else -1) * (T237048 n j : ℤ)

/-- The symmetric representation of `sigma(n)` consists of two octagons:
row `n` of A249223 has length at least 4, its first 3 entries are strictly positive
(forming the two symmetric 8-sided parts), and all remaining entries are 0. -/
def isTwoOctagons (n : ℕ) : Prop :=
  4 ≤ rowLen n ∧
  (∀ k ∈ Finset.Icc 1 3, 0 < width249223 n k) ∧
  (∀ k ∈ Finset.Icc 4 (rowLen n), width249223 n k = 0)

/-- Both conjectures for OEIS A362866:
1. Every number `n` in A362866 has width 1 on all three positive diagonal slices of its octagons.
2. `n` belongs to A362866 if and only if `n = 2 * p` for a prime `p > 3`. -/
theorem main :
    (∀ n : ℕ, isTwoOctagons n → ∀ k ∈ Finset.Icc 1 3, width249223 n k = 1) ∧
    (∀ n : ℕ, isTwoOctagons n ↔ ∃ p : ℕ, Nat.Prime p ∧ 3 < p ∧ n = 2 * p) := by
  sorry

end OMA.S_oeis_a362866
