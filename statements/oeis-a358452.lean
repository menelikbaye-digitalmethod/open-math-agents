import Mathlib

/-!
# A358452: sign pattern of the inverse Euler transform of (n if n prime, else 1)

Source: https://oeis.org/A358452
Credit: @max-otc

Claim: for n ≥ 3, sign(a(n)) + (-1)^n = 0, where a is the inverse Euler transform of b(n) = n if n is prime, else 1.
Conventions: b(0) = 1. For n ≥ 1, a(n) is characterised by the standard recurrence
n*b(n) = Σ_{k=1}^n c(k) b(n-k), with c(k) = Σ_{d | k} d*a(d). This is equivalent to
∏_{k≥1} (1-x^k)^(-a(k)) = Σ b(n) x^n. The value a 0 is unconstrained and not used.
The statement quantifies over all integer sequences a satisfying the recurrence for n ≥ 1.
-/

namespace OMA.S_oeis_a358452

/-- The sequence being transformed: b 0 = 1, b n = n for n prime, b n = 1 otherwise. -/
def b (n : ℕ) : ℤ := if n.Prime then (n : ℤ) else 1

/-- The recurrence characterising the inverse Euler transform a of b (for n ≥ 1). -/
def IsInvEuler (a : ℕ → ℤ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (n : ℤ) * b n = ∑ k ∈ Finset.Icc 1 n, (∑ d ∈ k.divisors, (d : ℤ) * a d) * b (n - k)

theorem main : ∀ a : ℕ → ℤ, IsInvEuler a → ∀ n : ℕ, 3 ≤ n → Int.sign (a n) + (-1) ^ n = 0 := by
  sorry

end OMA.S_oeis_a358452
