import OMAReductions.R_oeis_a229110_R1
import Mathlib

-- Reduction oeis-a229110.R1.H2.R1: no odd n is k-perfect (sigma(n) = k n) for k ≥ 3.
-- For odd n, sigma(n) is odd exactly when n is a square (the divisors pair up as d ↔ n / d), and
-- k n has the parity of k. So the two mixed cases are impossible by parity alone (H1, elementary):
-- an odd square with k even, and an odd non-square with k odd. What remains is an odd square with
-- k odd (H2) and an odd non-square with k even (H3).

namespace OMA.R_oeis_a229110_R1_H2_R1

/-- Parity mismatch: an odd `n` with `IsSquare n ↔ Even k` is not `k`-perfect. -/
def H1 : Prop := ∀ n k : ℕ, Odd n → 3 ≤ k → (IsSquare n ↔ Even k) →
  OMA.S_oeis_a229110.sigmaFun n ≠ k * n

/-- An odd square is not `k`-perfect for odd `k ≥ 3`. -/
def H2 : Prop := ∀ n k : ℕ, Odd n → 3 ≤ k → IsSquare n → Odd k →
  OMA.S_oeis_a229110.sigmaFun n ≠ k * n

/-- An odd non-square is not `k`-perfect for even `k ≥ 3`. -/
def H3 : Prop := ∀ n k : ℕ, Odd n → 3 ≤ k → ¬ IsSquare n → Even k →
  OMA.S_oeis_a229110.sigmaFun n ≠ k * n

theorem main : H1 → H2 → H3 → OMA.R_oeis_a229110_R1.H2 := by
  intro h1 h2 h3 n k hn hk
  by_cases hsq : IsSquare n
  · rcases Nat.even_or_odd k with he | ho
    · exact h1 n k hn hk (iff_of_true hsq he)
    · exact h2 n k hn hk hsq ho
  · rcases Nat.even_or_odd k with he | ho
    · exact h3 n k hn hk hsq he
    · exact h1 n k hn hk (iff_of_false hsq (Nat.not_even_iff_odd.mpr ho))

end OMA.R_oeis_a229110_R1_H2_R1
