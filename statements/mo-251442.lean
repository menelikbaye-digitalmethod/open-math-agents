import Mathlib

namespace OMA.S_mo_251442

/-- Carries when adding k and r-k in base p, one per affected column. -/
def carries (p r k : ℕ) : ℕ :=
  ((Finset.Ico 1 (Nat.log p r + 1)).filter
    (fun i => p ^ i ≤ k % p ^ i + (r - k) % p ^ i)).card

/-- A prime-by-prime carry criterion, including the zero binomial coefficients. -/
theorem main : ∀ k m n : ℕ, n.choose k ∣ m.choose k ↔
    m < k ∨ (k ≤ n ∧ ∀ p : ℕ, p.Prime → carries p n k ≤ carries p m k) := by sorry

end OMA.S_mo_251442
