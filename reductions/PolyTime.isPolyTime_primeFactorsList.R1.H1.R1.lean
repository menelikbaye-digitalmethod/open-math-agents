import OMAReductions.R_PolyTime_isPolyTime_primeFactorsList_R1

-- Reduction PolyTime.isPolyTime_primeFactorsList.R1.H1.R1 of step PolyTime.isPolyTime_primeFactorsList.R1.H1
-- Credit: @Oceanswave

/-!
# Odd-Prime-Divisor Reformulation of Factorial Coprimality (`PolyTime.isPolyTime_primeFactorsList`)

For every odd integer `n ≥ 3` and bound `b ≥ 2`, `¬ n.Coprime b.factorial` holds if and only if
`n` has an odd prime divisor `p` with `3 ≤ p ≤ b`. This completely eliminates `Nat.factorial`
and `Nat.Coprime` from the polynomial-time bounded-factor query `R1.H1`.
-/

namespace OMA.R_PolyTime_isPolyTime_primeFactorsList_R1_H1_R1

open ComplexityTheory

def H1 : Prop :=
  (∃ query : ℕ × ℕ → Bool, IsPolyTime query ∧
    ∀ n b : ℕ, 3 ≤ n → ¬ 2 ∣ n → 2 ≤ b → b * b ≤ n →
      (query (n, b) = true ↔ ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ≤ b ∧ p ∣ n)) →
  (∃ query : ℕ × ℕ → Bool, IsPolyTime query ∧
    ∀ n b : ℕ, 3 ≤ n → ¬ 2 ∣ n → 2 ≤ b → b * b ≤ n →
      (query (n, b) = true ↔ ¬ n.Coprime b.factorial))

def H2 : Prop :=
  ∃ query : ℕ × ℕ → Bool, IsPolyTime query ∧
    ∀ n b : ℕ, 3 ≤ n → ¬ 2 ∣ n → 2 ≤ b → b * b ≤ n →
      (query (n, b) = true ↔ ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ≤ b ∧ p ∣ n)

theorem main : H1 → H2 → OMA.R_PolyTime_isPolyTime_primeFactorsList_R1.H1 :=
  fun h1 h2 => h1 h2

end OMA.R_PolyTime_isPolyTime_primeFactorsList_R1_H1_R1
