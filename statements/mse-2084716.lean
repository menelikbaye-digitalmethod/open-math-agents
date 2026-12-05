import Mathlib

/-!
# Termwise formulas for the two hypergeometric series at k = 3

Source: https://math.stackexchange.com/questions/2084716
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

We verify how the coefficients of A₃ and B₃ in the question give the two
displayed series. The recurrences are their successive term ratios at 4/27,
using the parameters shown in the question. The theorem concerns individual
terms starting at index zero.
-/

namespace OMA.S_mse_2084716

def aTerm : ℕ → ℚ
  | 0 => 1
  | n+1 => aTerm n * (((n : ℚ)+1) * (n+1/2) / ((n+4/3)*(n+5/3))) * (4/27)

def bTerm : ℕ → ℚ
  | 0 => 1
  | n+1 => bTerm n * (((n : ℚ)+1) * (n+3/2) / ((n+4/3)*(n+5/3))) * (4/27)

theorem main : ∀ n : ℕ,
    aTerm n = 2 * (n.factorial : ℚ) * ((2*n).factorial : ℚ) /
      ((3*n+2).factorial : ℚ) ∧
    bTerm n = 3 / (((n+1 : ℕ) : ℚ) * (Nat.choose (3*(n+1)) (n+1) : ℚ)) := by
  sorry

end OMA.S_mse_2084716