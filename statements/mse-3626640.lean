import Mathlib

/-!
# Five primitive Fermat–Catalan solutions

Source: https://math.stackexchange.com/questions/3626640
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

The question lists five explicit large Fermat–Catalan solutions and asks how they were
found. We verify the five listed examples. Primitivity is expressed by pairwise
coprimality of the bases. The reciprocal exponent bound is cleared by multiplying by
the positive product of the three exponents.
-/

namespace OMA.S_mse_3626640

def IsSolution (a b c m n k : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < m ∧ 0 < n ∧ 0 < k ∧
  Nat.Coprime a b ∧ Nat.Coprime b c ∧ Nat.Coprime c a ∧
  n * k + m * k + m * n < m * n * k ∧ a ^ m + b ^ n = c ^ k

theorem main :
    IsSolution 33 1549034 15613 8 2 3 ∧
    IsSolution 1414 2213459 65 3 2 7 ∧
    IsSolution 9262 15312283 113 3 2 7 ∧
    IsSolution 17 76271 21063928 7 3 2 ∧
    IsSolution 43 96222 30042907 8 3 2 := by
  sorry

end OMA.S_mse_3626640