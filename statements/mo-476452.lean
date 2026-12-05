import Mathlib

/-! Source: https://mathoverflow.net/questions/476452 -/

namespace OMA.S_mo_476452

/-- The linear coefficients are b₁=1, b₂=2-c, b₃=c-1, b₄=1-c. -/
def seq (c : ℕ) : ℕ → ℤ
  | 0 => c
  | 1 => (c:ℤ) + 1
  | n+2 => ((n:ℤ)+4-c) * seq c (n+1) + ((c:ℤ)-1)*((n:ℤ)+1)*seq c n

def ratio (c n : ℕ) : ℚ := (seq c (n+1) : ℚ) / (seq c n : ℚ)

/-- Constant arithmetic cost at any sum of indices, including a doubled index. -/
def formula (c k : ℕ) : ℚ := ((k:ℚ)+1)*((k:ℚ)+c+1)/((k:ℚ)+c)

theorem main : ∀ c : ℕ, 2 ≤ c →
    (∀ n, seq c n = ((n:ℤ)+c)*(n.factorial:ℤ)) ∧
    (∀ n u, ratio c (n+u) = formula c (n+u)) ∧
    ∀ n, ratio c (2*n) = formula c (2*n) := by sorry

end OMA.S_mo_476452
