import FormalConjectures.ErdosProblems.«891»

-- Reduction Erdos891.erdos_891.R1
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos891_erdos_891_R1

open Nat Filter Finset
open scoped ArithmeticFunction.omega

def H1 : Prop :=
  (
  ∀ k P : ℕ, 2 ≤ k → P.Prime → ((Finset.Icc 1 P).filter Nat.Prime).card = k →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ j : ℕ, j < (∏ p ∈ (Finset.Icc 1 P).filter Nat.Prime, p) ∧
        k < (n + j).primeFactors.card
  ) →
  ∀ k ≥ 2, ∀ᶠ n in atTop,
    ∃ m ∈ Ico n (n + ∏ i ∈ range k, i.nth Nat.Prime), k < ω m

def H2 : Prop :=
  ∀ k P : ℕ, 2 ≤ k → P.Prime → ((Finset.Icc 1 P).filter Nat.Prime).card = k →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ j : ℕ, j < (∏ p ∈ (Finset.Icc 1 P).filter Nat.Prime, p) ∧
        k < (n + j).primeFactors.card

theorem main : H1 → H2 → type_of% @Erdos891.erdos_891 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos891_erdos_891_R1
