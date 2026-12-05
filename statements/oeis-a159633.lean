import Mathlib

/-!
# OEIS A159633

Dimension of the Eisenstein subspace of the space of modular forms of weight `k/2`,
level `4*n` and trivial character, where `k ≥ 5` is odd.

Conjecture (Wouter Meeussen):
`a(n) = 2 * chi(n) - if (n + 2) % 4 = 0 then chi(n) / 2 else 0`,
where `chi(n) = Sum_{d | n} phi(gcd(d, n/d))`.
-/

namespace OMA.S_oeis_a159633

/-- `chi(n) = Sum_{d | n} phi(gcd(d, n/d))`. -/
def chi (n : ℕ) : ℕ :=
  ∑ d ∈ n.divisors, Nat.totient (Nat.gcd d (n / d))

/-- Sequence value given by the entry's conjectured expression. -/
def a (n : ℕ) : ℕ :=
  2 * chi n - (if (n + 2) % 4 = 0 then chi n / 2 else 0)

theorem main :
    ∀ n : ℕ,
      a n = 2 * chi n - (if (n + 2) % 4 = 0 then chi n / 2 else 0) := by
  sorry

end OMA.S_oeis_a159633
