import FormalConjectures.ErdosProblems.«839»

-- Reduction Erdos839.erdos_839.parts.i.R1
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos839_erdos_839_parts_i_R1

open Filter
open scoped ENNReal

def H1 : Prop :=
  (
  ∀ S : ℕ → ℕ, S 0 = 0 → 1 ≤ S 1 →
    (∀ n : ℕ, S (n + 1) - S n < S (n + 2) - S (n + 1)) →
    (∀ i j k : ℕ, j ≤ k → k < i → S (i + 1) - S i ≠ S (k + 1) - S j) →
    ∀ M N : ℕ, ∃ n : ℕ, N ≤ n ∧ M * n < S (n + 1) - S n
  ) →
  ∀ (a : ℕ → ℕ), (∀ n, 1 ≤ a n) → StrictMono a → Erdos839.SumOfConsecutiveFree a →
    atTop.limsup (fun n : ℕ => (a n : ℝ≥0∞) / n) = ⊤

def H2 : Prop :=
  ∀ S : ℕ → ℕ, S 0 = 0 → 1 ≤ S 1 →
    (∀ n : ℕ, S (n + 1) - S n < S (n + 2) - S (n + 1)) →
    (∀ i j k : ℕ, j ≤ k → k < i → S (i + 1) - S i ≠ S (k + 1) - S j) →
    ∀ M N : ℕ, ∃ n : ℕ, N ≤ n ∧ M * n < S (n + 1) - S n

theorem main : H1 → H2 → type_of% @Erdos839.erdos_839.parts.i :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos839_erdos_839_parts_i_R1
