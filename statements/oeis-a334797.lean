import Mathlib

/-!
# OEIS A334797: primes q with p-1 | q-1 or q-1 | p-1 for every prime p | 2^(q-1)-1

Source: https://oeis.org/A334797
Credit: Sudharsan Rajendiran

A334797 lists the primes `q` such that `p - 1 ∣ q - 1` or `q - 1 ∣ p - 1` for every prime
`p ∣ 2^(q-1) - 1`. The entry conjectures that the odd terms `q` for which `2^(q-1) - 1` is
squarefree are in A099596, the primes `p` such that A027644(p) = 8 p, where A027644(n) is the
denominator of the poly-Bernoulli number `B_n^(k)` with `k = 2`.

Conventions: following the formula in A027644,
`B_n^(2) = Sum_{j=0..n} (-1)^(n+j) j! Stirling2(n, j) (j+1)^(-2)`, computed in `ℚ` and A027644(n)
is its reduced denominator `Rat.den`. Stirling numbers of the second kind are defined by the usual
recurrence `S(n+1, k+1) = (k+1) S(n, k+1) + S(n, k)`. Natural-number subtraction is harmless here
since `q ≥ 2` and `2^(q-1) ≥ 1`.
-/

namespace OMA.S_oeis_a334797

/-- Stirling numbers of the second kind. -/
def stirling2 : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => (k + 1) * stirling2 n (k + 1) + stirling2 n k

/-- The poly-Bernoulli number `B_n^(2) = Sum_{j=0..n} (-1)^(n+j) j! S(n,j) / (j+1)^2`. -/
def polyBernoulli2 (n : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (n + 1),
    (-1 : ℚ) ^ (n + j) * (j.factorial : ℚ) * (stirling2 n j : ℚ) / ((j : ℚ) + 1) ^ 2

/-- A027644(n): the denominator of `B_n^(2)`. -/
def A027644 (n : ℕ) : ℕ :=
  (polyBernoulli2 n).den

/-- Membership in A099596: primes `p` with A027644(p) = 8 p. -/
def InA099596 (p : ℕ) : Prop :=
  Nat.Prime p ∧ A027644 p = 8 * p

/-- Membership in A334797: primes `q` such that `p - 1 ∣ q - 1` or `q - 1 ∣ p - 1` for every
prime `p ∣ 2^(q-1) - 1`. -/
def InA334797 (q : ℕ) : Prop :=
  Nat.Prime q ∧ ∀ p : ℕ, Nat.Prime p → p ∣ 2 ^ (q - 1) - 1 → (p - 1 ∣ q - 1 ∨ q - 1 ∣ p - 1)

theorem main :
    ∀ q : ℕ, InA334797 q → Odd q → Squarefree (2 ^ (q - 1) - 1) → InA099596 q := by
  sorry

end OMA.S_oeis_a334797
