import FormalConjectures.ErdosProblems.«891»

/-! Reduction of Erdős Problem 891 to its exceptional base case `k = 2` and a uniform
primorial-length lifting principle. -/

namespace OMA.R_Erdos891_erdos_891_R2

open Nat Filter Finset
open scoped ArithmeticFunction.omega

/-- Base case `k = 2`: in every sufficiently long primordial interval of length `2·3`,
some integer has more than two distinct prime factors. -/
def H1 : Prop :=
  ∀ᶠ n in atTop,
    ∃ m ∈ Ico n (n + ∏ i ∈ range 2, i.nth Nat.Prime), 2 < ω m

/-- Primorial lifting: if the eventual statement holds at parameter `k ≥ 2`, it can be lifted to
`k + 1`. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    (∀ᶠ n in atTop,
      ∃ m ∈ Ico n (n + ∏ i ∈ range k, i.nth Nat.Prime), k < ω m) →
    ∀ᶠ n in atTop,
      ∃ m ∈ Ico n (n + ∏ i ∈ range (k + 1), i.nth Nat.Prime), k + 1 < ω m

theorem main : H1 → H2 → type_of% @Erdos891.erdos_891 := by
  intro hbase hstep k hk
  have hall : ∀ j : ℕ, ∀ᶠ n in atTop,
      ∃ m ∈ Ico n (n + ∏ i ∈ range (2 + j), i.nth Nat.Prime), 2 + j < ω m := by
    intro j
    induction j with
    | zero => simpa [H1] using hbase
    | succ j ih => simpa [Nat.add_assoc] using hstep (2 + j) (by omega) ih
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = 2 + j := ⟨k - 2, by omega⟩
  exact hall j

end OMA.R_Erdos891_erdos_891_R2
