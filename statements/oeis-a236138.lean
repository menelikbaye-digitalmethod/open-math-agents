import Mathlib

/-!
# A236138: a(n) = |{0 < k < n: p = phi(k) + phi(n-k)/3 - 1, prime(p-1) - (p-1) and prime(p-1) - 2*prime((p-1)/2) are all prime}|, where phi(.) is Euler's totient function.

Source: https://oeis.org/A236138
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A236138 (Zhi-Wei Sun, Jan 19 2014), part (i): (i) a(n)
> 0 for all n > 73.

Conventions:
* The sequence has offset 1 (data 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ...).
* phi is the Euler totient function `Nat.totient`.
* prime(k) is the k-th prime with prime(1) = 2; since `Nat.nth Nat.Prime` is 0-indexed (`Nat.nth
  Nat.Prime 0 = 2`), prime(k) is `Nat.nth Nat.Prime (k - 1)` for k >= 1. The helper `pr k` below
  is prime(k).
* The quantity defined with a division must be an integer; this is expressed by multiplying out
  (e.g. 4*f = 4*phi(k) + phi(n-k)). Here p = phi(k) + phi(n-k)/3 - 1 is written 3*(p + 1) =
  3*phi(k) + phi(n-k).
* Subtractions are truncated; a truncated value 0 is not prime, as in the intended reading. For p
  = 2 the term prime((p-1)/2) = prime(0) does not occur in a valid term, since prime(1) - 1 = 1 is
  not prime.
* a(n) > 0 says that a number k with the property in the OEIS name exists; this existence
  statement is what is formalized.
-/

namespace OMA.S_oeis_a236138

/-- prime(k), the k-th prime with prime(1) = 2 (for k >= 1). -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- The conjecture recorded in A236138. -/
theorem main : ∀ n : ℕ, 73 < n → ∃ k p : ℕ, 0 < k ∧ k < n ∧
    3 * (p + 1) = 3 * Nat.totient k + Nat.totient (n - k) ∧ p.Prime ∧
    (pr (p - 1) - (p - 1)).Prime ∧ (pr (p - 1) - 2 * pr ((p - 1) / 2)).Prime := by
  sorry

end OMA.S_oeis_a236138
