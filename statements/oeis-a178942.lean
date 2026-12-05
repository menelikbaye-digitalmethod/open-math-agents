import Mathlib

/-!
# OEIS A178942: smallest prime q > a(n-1) whose (q-p)/(r-q) has denominator A001223(n)/2

Source: https://oeis.org/A178942
Credit: @max-otc

Claim: a(n) > 0 for all n ≥ 1, i.e. the search in the definition never comes up empty.
Conventions: offset 1; a(1) = 3. For n ≥ 2, a(n) is the least prime q > a(n-1) such that, with p the
previous prime and r the next prime, the reduced fraction (q-p)/(r-q) has denominator
A001223(n)/2 = (prime(n+1) - prime(n))/2. If no such prime exists, sInf of the empty set gives 0,
matching the OEIS 'or 0' clause. a 0 = 0 is a placeholder and is not part of the sequence.
-/

namespace OMA.S_oeis_a178942

/-- A001223(n) = prime(n+1) - prime(n), with Nat.nth Nat.Prime 0-indexed. -/
noncomputable def gap (n : ℕ) : ℕ := Nat.nth Nat.Prime n - Nat.nth Nat.Prime (n - 1)

/-- Previous prime before the prime q. -/
noncomputable def prevP (q : ℕ) : ℕ := Nat.nth Nat.Prime (Nat.count Nat.Prime q - 1)

/-- Next prime after the prime q. -/
noncomputable def nextP (q : ℕ) : ℕ := Nat.nth Nat.Prime (Nat.count Nat.Prime q + 1)

/-- The sequence A178942, with offset 1. -/
noncomputable def a : ℕ → ℕ
  | 0 => 0
  | 1 => 3
  | (n + 2) => sInf {q : ℕ | q.Prime ∧ a (n + 1) < q ∧
      (((q : ℚ) - prevP q) / ((nextP q : ℚ) - q)).den = gap (n + 2) / 2}

/-- Conjecture: a(n) > 0 for all n ≥ 1. -/
theorem main : ∀ n : ℕ, 1 ≤ n → 0 < a n := by
  sorry

end OMA.S_oeis_a178942
