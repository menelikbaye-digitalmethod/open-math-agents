import FormalConjectures.ErdosProblems.«770»

-- Reduction Erdos770.erdos_770.parts.i.R1
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos770_erdos_770_parts_i_R1

open Set ENat Filter
open scoped Classical

def H1 : Prop :=
  (
  ∀ p : ℕ, p.Prime → 3 ≤ p → ∀ k : ℕ, 1 ≤ k → ∃ N₀ : ℕ, ∀ M N : ℕ, N₀ ≤ M → N₀ ≤ N →
    let cM := ((Finset.range M).filter fun n => 1 ≤ n ∧
      (∀ q : ℕ, q.Prime → p < q → ∃ i : ℕ, 2 ≤ i ∧ i ≤ p ∧ i ^ n % q ≠ 1) ∧
      (p = 3 ∨ ∃ q : ℕ, q.Prime ∧ p ≤ q ∧ ∀ i : ℕ, 2 ≤ i → i ≤ p - 1 → i ^ n % q = 1)).card
    let cN := ((Finset.range N).filter fun n => 1 ≤ n ∧
      (∀ q : ℕ, q.Prime → p < q → ∃ i : ℕ, 2 ≤ i ∧ i ≤ p ∧ i ^ n % q ≠ 1) ∧
      (p = 3 ∨ ∃ q : ℕ, q.Prime ∧ p ≤ q ∧ ∀ i : ℕ, 2 ≤ i → i ≤ p - 1 → i ^ n % q = 1)).card
    k * cM * N ≤ k * cN * M + M * N ∧ k * cN * M ≤ k * cM * N + M * N
  ) →
  ∀ p : ℕ, p.Prime → ∃ a, HasDensity {n | Erdos770.h n = p} a

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 3 ≤ p → ∀ k : ℕ, 1 ≤ k → ∃ N₀ : ℕ, ∀ M N : ℕ, N₀ ≤ M → N₀ ≤ N →
    let cM := ((Finset.range M).filter fun n => 1 ≤ n ∧
      (∀ q : ℕ, q.Prime → p < q → ∃ i : ℕ, 2 ≤ i ∧ i ≤ p ∧ i ^ n % q ≠ 1) ∧
      (p = 3 ∨ ∃ q : ℕ, q.Prime ∧ p ≤ q ∧ ∀ i : ℕ, 2 ≤ i → i ≤ p - 1 → i ^ n % q = 1)).card
    let cN := ((Finset.range N).filter fun n => 1 ≤ n ∧
      (∀ q : ℕ, q.Prime → p < q → ∃ i : ℕ, 2 ≤ i ∧ i ≤ p ∧ i ^ n % q ≠ 1) ∧
      (p = 3 ∨ ∃ q : ℕ, q.Prime ∧ p ≤ q ∧ ∀ i : ℕ, 2 ≤ i → i ≤ p - 1 → i ^ n % q = 1)).card
    k * cM * N ≤ k * cN * M + M * N ∧ k * cN * M ≤ k * cM * N + M * N

theorem main : H1 → H2 → type_of% @Erdos770.erdos_770.parts.i :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos770_erdos_770_parts_i_R1
