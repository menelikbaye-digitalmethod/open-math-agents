import Mathlib

/-!
# Inequality for Stirling numbers of the second kind

Source: https://mathoverflow.net/questions/262018

Credit: @max-otc

Claim: for n ≥ k ≥ 1, (1 + 1/n)^k * S(n+1, k+1) ≥ (1 + 1/k)^n * S(n, k), where S is the Stirling number of the second kind.
Conventions: S is defined by the standard recurrence S(n+1,k+1) = (k+1) S(n,k+1) + S(n,k), with S(0,0)=1, S(0,k+1)=0, S(n+1,0)=0. The inequality is stated over ℚ.
-/

namespace OMA.S_mo_262018

/-- Stirling numbers of the second kind via the standard recurrence. -/
def stirling2 : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => (k + 1) * stirling2 n (k + 1) + stirling2 n k

theorem main : ∀ n k : ℕ, 1 ≤ k → k ≤ n →
    (1 + 1 / (n : ℚ)) ^ k * (stirling2 (n + 1) (k + 1) : ℚ) ≥
      (1 + 1 / (k : ℚ)) ^ n * (stirling2 n k : ℚ) := by
  sorry

end OMA.S_mo_262018
