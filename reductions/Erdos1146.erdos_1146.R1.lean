import FormalConjectures.ErdosProblems.«1146»

-- Reduction Erdos1146.erdos_1146.R1
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos1146_erdos_1146_R1

open scoped Classical

def H1 : Prop :=
  (
  ∀ B : Set ℕ,
    (∃ p q : ℕ, 0 < p ∧ 0 < q ∧ ∀ n : ℕ, 1 ≤ n →
      p * n ≤ q * ((Finset.Ioc 0 n).filter fun x => x ∈ B).card) →
    (∃ m : ℕ, 1 ≤ m ∧ m ∉ B) →
    ∃ r s : ℕ, 0 < s ∧
      (∃ N : ℕ, 1 ≤ N ∧ s * ((Finset.Ioc 0 N).filter fun x => x ∈ B).card < r * N) ∧
      ∀ n : ℕ, 1 ≤ n →
        r * n ≤ s * ((Finset.Ioc 0 n).filter fun x =>
          x ∈ B ∨ ∃ a b : ℕ, 2 ^ a * 3 ^ b ≤ x ∧
            (x = 2 ^ a * 3 ^ b ∨ x - 2 ^ a * 3 ^ b ∈ B)).card
  ) →
  Erdos1146.IsEssentialComponent { k | ∃ m n : ℕ, k = 2 ^ m * 3 ^ n }

def H2 : Prop :=
  ∀ B : Set ℕ,
    (∃ p q : ℕ, 0 < p ∧ 0 < q ∧ ∀ n : ℕ, 1 ≤ n →
      p * n ≤ q * ((Finset.Ioc 0 n).filter fun x => x ∈ B).card) →
    (∃ m : ℕ, 1 ≤ m ∧ m ∉ B) →
    ∃ r s : ℕ, 0 < s ∧
      (∃ N : ℕ, 1 ≤ N ∧ s * ((Finset.Ioc 0 N).filter fun x => x ∈ B).card < r * N) ∧
      ∀ n : ℕ, 1 ≤ n →
        r * n ≤ s * ((Finset.Ioc 0 n).filter fun x =>
          x ∈ B ∨ ∃ a b : ℕ, 2 ^ a * 3 ^ b ≤ x ∧
            (x = 2 ^ a * 3 ^ b ∨ x - 2 ^ a * 3 ^ b ∈ B)).card

theorem main : H1 → H2 → type_of% @Erdos1146.erdos_1146 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos1146_erdos_1146_R1
