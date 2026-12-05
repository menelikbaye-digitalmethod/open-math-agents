import Mathlib

/-!
# OEIS A365048: prime hailstone map reaches 3

Source: https://oeis.org/A365048

Credit: @max-otc

Claim: iterating the hailstone map on odd primes always reaches 3.
The map sends P to the smallest prime ≥ P + (P-1)/2 if P+1 ≡ 0 (mod 6), and otherwise to the largest prime ≤ (P+1)/2.
Conventions: P is an odd prime, so both divisions by 2 are exact in ℕ. The state is reached after k ≥ 0 steps (k = 0 allowed, so 3 itself counts).
-/

namespace OMA.S_oeis_a365048

/-- Smallest prime that is at least `m`. -/
noncomputable def nextPrime (m : ℕ) : ℕ := sInf {q : ℕ | q.Prime ∧ m ≤ q}

/-- Largest prime that is at most `m`. -/
noncomputable def prevPrime (m : ℕ) : ℕ := sSup {q : ℕ | q.Prime ∧ q ≤ m}

/-- The hailstone map on primes from A365048. -/
noncomputable def step (P : ℕ) : ℕ :=
  if (P + 1) % 6 = 0 then nextPrime (P + (P - 1) / 2) else prevPrime ((P + 1) / 2)

theorem main : ∀ p : ℕ, p.Prime → p ≠ 2 → ∃ k : ℕ, step^[k] p = 3 := by
  sorry

end OMA.S_oeis_a365048
