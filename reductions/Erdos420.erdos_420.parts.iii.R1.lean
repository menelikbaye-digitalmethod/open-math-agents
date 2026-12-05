import FormalConjectures.ErdosProblems.«420»

-- Reduction Erdos420.erdos_420.parts.iii.R1
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos420_erdos_420_parts_iii_R1

open Filter

def H1 : Prop :=
  (
  ∀ g : ℕ → ℕ, g 0 = 0 → Monotone g →
    (∀ n : ℕ, 1 ≤ n → Real.exp (g n : ℝ) ≤ (n : ℝ)) →
    (∀ M : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → M ≤ g n) →
    ∀ a b c d : ℕ, 0 < b → 0 < d → b ≤ a → a * d < c * b →
      ∃ n : ℕ,
        a * (∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (n.factorial.factorization p + 1)) <
          b * (∏ p ∈ (Finset.Icc 1 (n + g n)).filter Nat.Prime,
            ((n + g n).factorial.factorization p + 1)) ∧
        d * (∏ p ∈ (Finset.Icc 1 (n + g n)).filter Nat.Prime,
            ((n + g n).factorial.factorization p + 1)) <
          c * (∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (n.factorial.factorization p + 1))
  ) →
  ∀ f : ℕ → ℝ, Monotone f → (∀ n, f n ≤ Real.log n) → Tendsto f atTop atTop →
    Set.Ioi (1 : ℝ) ⊆ closure (Set.range (Erdos420.F f))

def H2 : Prop :=
  ∀ g : ℕ → ℕ, g 0 = 0 → Monotone g →
    (∀ n : ℕ, 1 ≤ n → Real.exp (g n : ℝ) ≤ (n : ℝ)) →
    (∀ M : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → M ≤ g n) →
    ∀ a b c d : ℕ, 0 < b → 0 < d → b ≤ a → a * d < c * b →
      ∃ n : ℕ,
        a * (∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (n.factorial.factorization p + 1)) <
          b * (∏ p ∈ (Finset.Icc 1 (n + g n)).filter Nat.Prime,
            ((n + g n).factorial.factorization p + 1)) ∧
        d * (∏ p ∈ (Finset.Icc 1 (n + g n)).filter Nat.Prime,
            ((n + g n).factorial.factorization p + 1)) <
          c * (∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (n.factorial.factorization p + 1))

theorem main : H1 → H2 → type_of% @Erdos420.erdos_420.parts.iii :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos420_erdos_420_parts_iii_R1
