import Mathlib

/-!
# OEIS A246789: a(n) = A246778(A005669(n))

Source: https://oeis.org/A246789
Credit: Sudharsan Rajendiran

A005669 lists the indices `k` of primes where a record (largest so far) prime gap occurs:
`prime(k+1) - prime(k) > prime(j+1) - prime(j)` for all `1 ≤ j < k`. A246778(n) is
`floor(prime(n)^(1+1/n)) - prime(n)`, and A246789(n) = A246778(A005669(n)).
Conjecture (comment on A246789): `prime(A005669(n))^(1+1/A005669(n)) - prime(A005669(n))` is a
strictly increasing function of `n` (`n ≥ 1`). The comment notes that this would imply that
A246789 is (weakly) increasing; we state the first, stronger conjecture.

Conventions: `prime k = Nat.nth Nat.Prime (k - 1)` for `k ≥ 1` (so `prime 1 = 2`);
`A005669 n = Nat.nth IsRecordGap (n - 1)` for `n ≥ 1`; the power is the real power `Real.rpow`.
-/

namespace OMA.S_oeis_a246789

/-- The `k`-th prime for `k ≥ 1` (`prime 1 = 2`). -/
noncomputable def prime (k : ℕ) : ℕ :=
  Nat.nth Nat.Prime (k - 1)

/-- The gap `prime(k+1) - prime(k)`. -/
noncomputable def gap (k : ℕ) : ℕ :=
  prime (k + 1) - prime k

/-- `k` is in A005669: `k ≥ 1` and the gap after `prime k` exceeds every earlier gap. -/
def IsRecordGap (k : ℕ) : Prop :=
  1 ≤ k ∧ ∀ j : ℕ, 1 ≤ j → j < k → gap j < gap k

/-- A005669(n) for `n ≥ 1`. -/
noncomputable def A005669 (n : ℕ) : ℕ :=
  Nat.nth IsRecordGap (n - 1)

/-- `prime(A005669(n))^(1+1/A005669(n)) - prime(A005669(n))`, as a real number. -/
noncomputable def f (n : ℕ) : ℝ :=
  ((prime (A005669 n) : ℝ) ^ (1 + 1 / (A005669 n : ℝ))) - (prime (A005669 n) : ℝ)

theorem main : ∀ m n : ℕ, 1 ≤ m → m < n → f m < f n := by
  sorry

end OMA.S_oeis_a246789
