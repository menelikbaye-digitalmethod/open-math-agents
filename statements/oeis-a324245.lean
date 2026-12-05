import Mathlib

/-!
# OEIS A324245: modified Collatz map of Vaillant and Delarue

Source: https://oeis.org/A324245
Credit: @max-otc

Claim: iterating the map a : ℕ → ℕ from any starting value n ≥ 0 eventually reaches 0.
Conventions: offset 0; a(n) = (3n+1)/2 for n odd, 3n/4 for n ≡ 0 mod 4, (n-2)/4 for n ≡ 2 mod 4.
All divisions are exact in these cases, so natural-number division is safe.
-/

namespace OMA.S_oeis_a324245

/-- The modified Collatz map A324245. -/
def a (n : ℕ) : ℕ :=
  if n % 2 = 1 then (3 * n + 1) / 2
  else if n % 4 = 0 then 3 * n / 4
  else (n - 2) / 4

theorem main : ∀ n : ℕ, ∃ k : ℕ, a^[k] n = 0 := by
  sorry

end OMA.S_oeis_a324245
