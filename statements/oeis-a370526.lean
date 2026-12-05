import Mathlib

/-!
# OEIS A370526: Fibonacci-like sequence with factors of 3 removed always becomes periodic

Source: https://oeis.org/A370526
Credit: Sudharsan Rajendiran

For positive integers `n, k` let `b(0) = n`, `b(1) = k` and `b(i) = A038502(b(i-1) + b(i-2))`,
where A038502(m) is `m` with all factors 3 removed. A370526 is the square array `T(n, k)` giving
the number of steps until `b` reaches its cyclic part, or `-1` if no cycle exists. The entry
conjectures that `T(n, k) ≥ 0`, i.e. that for all `n, k ≥ 1` the sequence `b` is eventually
periodic. We state that conjecture.

Conventions: `A038502(m) = m / 3^(v_3(m))` with `v_3 = padicValNat 3`; eventually periodic means
there are `N` and a period `P > 0` with `b(i + P) = b(i)` for all `i ≥ N`. (A Python computation
of the preperiod with this `b` reproduces all listed terms of the array.)
-/

namespace OMA.S_oeis_a370526

/-- A038502(m): `m` with all factors of 3 removed. -/
def remove3 (m : ℕ) : ℕ := m / 3 ^ padicValNat 3 m

/-- `b n k i`: `b(0) = n`, `b(1) = k`, `b(i) = A038502(b(i-2) + b(i-1))`. -/
def b (n k : ℕ) : ℕ → ℕ
  | 0 => n
  | 1 => k
  | i + 2 => remove3 (b n k i + b n k (i + 1))

/-- Conjecture: for all positive `n, k` the sequence `b` is eventually periodic (`T(n, k) ≥ 0`). -/
theorem main : ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
    ∃ N P : ℕ, 0 < P ∧ ∀ i, N ≤ i → b n k (i + P) = b n k i := by
  sorry

end OMA.S_oeis_a370526
