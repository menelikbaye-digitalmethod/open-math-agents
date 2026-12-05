import Mathlib

/-!
# A246778: a(n) = floor(prime(n)^(1+1/n)) - prime(n).

Source: https://oeis.org/A246778

Comment line of A246778 (double quotation marks replaced by single ones here):
  The Firoozbakht Conjecture, 'prime(n)^(1/n) is a strictly decreasing function of n' is true
  if and only if a(n) - A001223(n) is nonnegative for all n.
Offset 1 (data 2, 2, 3, 4, 6, 6, 8, 8, 9, 11, ...). prime(n) is the n-th prime (A000040):
prime(1) = 2, prime(2) = 3, ...; here prime(n) = Nat.nth Nat.Prime (n - 1). A001223(n) =
prime(n+1) - prime(n) is the n-th gap between consecutive primes (offset 1). Powers with real
exponents are Real.rpow and floor is Int.floor. The Firoozbakht conjecture is stated as: the
function n |-> prime(n)^(1/n) is strictly decreasing on n >= 1. 'For all n' means every n >= 1,
the offset of both sequences. The claim is the equivalence of the two statements; it does not
assert either of them (the entry's remark that the conjecture is verified below 4*10^18 is not
part of the claim).
-/

namespace OMA.S_oeis_a246778

/-- prime(n), the n-th prime (A000040, offset 1). -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- A246778: a(n) = floor(prime(n)^(1+1/n)) - prime(n). -/
noncomputable def a (n : ℕ) : ℤ :=
  ⌊(prime n : ℝ) ^ (1 + 1 / (n : ℝ))⌋ - (prime n : ℤ)

/-- A001223: the gap prime(n+1) - prime(n) between consecutive primes (offset 1). -/
noncomputable def gap (n : ℕ) : ℤ := (prime (n + 1) : ℤ) - (prime n : ℤ)

/-- The Firoozbakht conjecture (prime(n)^(1/n) strictly decreasing for n >= 1) holds if and only
if a(n) - A001223(n) >= 0 for every n >= 1. -/
theorem main :
    StrictAntiOn (fun n : ℕ => (prime n : ℝ) ^ (1 / (n : ℝ))) (Set.Ici 1) ↔
      ∀ n : ℕ, 1 ≤ n → 0 ≤ a n - gap n := by
  sorry

end OMA.S_oeis_a246778
