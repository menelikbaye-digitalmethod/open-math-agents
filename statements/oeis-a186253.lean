import Mathlib

/-!
# A186253: indices of zeros of `u(n) = |u(n-1) - gcd(u(n-1), n-1)|`, `u(1) = 1`

Source: https://oeis.org/A186253
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

Let `u(1) = 1` and `u(n) = |u(n-1) - gcd(u(n-1), n-1)|` (A261301). A186253 lists the indices
`n` with `u(n) = 0`: 2, 5, 11, 23, 47, 79, 157, 313, 619, 1237, 2473, 4909, ...

Conjecture (OEIS comment, case `m = 1`): it appears that `a(n)` is prime for `n >= 1`, that
is, every index `n` with `u(n) = 0` is a prime number.

Formalization notes:
* `v k` below is `u(k+1)`, so that the recursion starts at `v 0 = u(1) = 1` and reads
  `v (k+1) = |v k - gcd(v k, k+1)|`. The zeros of `u` are the `k + 1` with `v k = 0`.
* The same comment conjectures, for the general recursion with `m*n - 1` in place of `n - 1`,
  primality only for large indices; and a formula line conjectures `a(n) ~ c*2^n` with an
  approximate constant. Neither is stated here.
-/

namespace OMA.S_oeis_a186253

/-- `v k = u(k+1)`, where `u(1) = 1` and `u(n) = |u(n-1) - gcd(u(n-1), n-1)|`. -/
def v : ℕ → ℕ
  | 0 => 1
  | (k + 1) => Int.natAbs ((v k : ℤ) - (Nat.gcd (v k) (k + 1) : ℤ))

/-- Every index `n = k + 1` with `u(n) = 0` is prime. -/
theorem main : ∀ k : ℕ, v k = 0 → (k + 1).Prime := by
  sorry

end OMA.S_oeis_a186253
