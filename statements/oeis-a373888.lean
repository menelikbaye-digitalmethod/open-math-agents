import Mathlib

/-!
# OEIS A373888: longest arithmetic progression of primes ending with prime(n)

Source: https://oeis.org/A373888
Credit: @max-otc

a(n) is the greatest k such that there is d > 0 with prime(n) - j*d prime for j = 0..k-1.
Conjecture stated: a(n) >= 3 for all n >= 13.
Conventions: offset 1, prime(n) = Nat.nth Nat.Prime (n-1). Every term of the progression must be a
positive prime (j*d < p is required, so there is no truncated subtraction).
Not stated here: the conjecture that a(n) tends to infinity.
-/

namespace OMA.S_oeis_a373888

/-- There is a progression of k primes with common difference d > 0 ending at p. -/
def HasAP (p k : ℕ) : Prop :=
  ∃ d ∈ Finset.range (p + 1), 0 < d ∧ ∀ j < k, j * d < p ∧ Nat.Prime (p - j * d)

instance (p k : ℕ) : Decidable (HasAP p k) := by
  unfold HasAP; infer_instance

/-- a(n): length of the longest arithmetic progression of primes ending with prime(n). -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.findGreatest (fun k => HasAP (Nat.nth Nat.Prime (n - 1)) k) (Nat.nth Nat.Prime (n - 1))

theorem main : ∀ n : ℕ, 13 ≤ n → 3 ≤ a n := by
  sorry

end OMA.S_oeis_a373888
