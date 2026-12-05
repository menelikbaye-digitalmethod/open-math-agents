import FormalConjectures.ErdosProblems.«680»

-- Reduction Erdos680.erdos_680.parts.ii.R1
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos680_erdos_680_parts_ii_R1

open Real

def H1 : Prop :=
  (
  ∀ m : ℕ, 1 ≤ m → ∃ C : ℕ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    ∀ k : ℕ, 1 ≤ k → ∃ p : ℕ, p.Prime ∧ p ∣ (n + k) ∧
      (p : ℝ) ≤ Real.exp ((1 + 1 / (m : ℝ)) * Real.sqrt (k : ℝ)) + (C : ℝ)
  ) →
  ∀ ε > 0, ∃ C > 0,
    ¬ ∀ᶠ (n : ℕ) in Filter.atTop, ∃ k ≠ 0,
    Nat.minFac (n + k) > exp ((1 + ε) * √k) + C

def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ C : ℕ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    ∀ k : ℕ, 1 ≤ k → ∃ p : ℕ, p.Prime ∧ p ∣ (n + k) ∧
      (p : ℝ) ≤ Real.exp ((1 + 1 / (m : ℝ)) * Real.sqrt (k : ℝ)) + (C : ℝ)

theorem main : H1 → H2 → type_of% @Erdos680.erdos_680.parts.ii :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos680_erdos_680_parts_ii_R1
