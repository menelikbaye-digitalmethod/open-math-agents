import FormalConjectures.ErdosProblems.«950»

-- Reduction Erdos950.erdos_950.parts.i.R1
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos950_erdos_950_parts_i_R1

open Filter
open scoped Nat.Prime

def H1 : Prop :=
  (
  (∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    1 - 1 / (m : ℚ) ≤ ∑ p ∈ (Finset.range n).filter Nat.Prime, (1 : ℚ) / (n - p : ℚ)) ∧
  (∀ m : ℕ, 1 ≤ m → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    ∑ p ∈ (Finset.range n).filter Nat.Prime, (1 : ℚ) / (n - p : ℚ) ≤ 1 + 1 / (m : ℚ))
  ) →
  atTop.liminf (fun n : ℕ ↦ (Erdos950.f n : EReal)) = 1

def H2 : Prop :=
  (∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    1 - 1 / (m : ℚ) ≤ ∑ p ∈ (Finset.range n).filter Nat.Prime, (1 : ℚ) / (n - p : ℚ)) ∧
  (∀ m : ℕ, 1 ≤ m → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    ∑ p ∈ (Finset.range n).filter Nat.Prime, (1 : ℚ) / (n - p : ℚ) ≤ 1 + 1 / (m : ℚ))

theorem main : H1 → H2 → type_of% @Erdos950.erdos_950.parts.i :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos950_erdos_950_parts_i_R1
