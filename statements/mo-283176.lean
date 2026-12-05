import Mathlib

namespace OMA.S_mo_283176

/-- A lower bound for the number of binary n-by-n matrices of rational
rank k, obtained by leaving k(n-k) entries free beside an identity block. -/
theorem main : ∀ n k : ℕ, k ≤ n →
    2 ^ (k * (n - k)) ≤ Nat.card
      {A : Matrix (Fin n) (Fin n) Bool //
        (A.map fun b => if b then (1 : ℚ) else 0).rank = k} := by
  sorry

end OMA.S_mo_283176
