import FormalConjectures.ErdosProblems.«665»

-- Reduction Erdos665.erdos_665.R1
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos665_erdos_665_R1

open Filter

def H1 : Prop :=
  (
  ∃ C N : ℕ, 1 ≤ C ∧ ∀ n : ℕ, N ≤ n →
    ∃ H : Finset (Finset (Fin n)),
      (∀ e ∈ H, 2 ≤ e.card ∧ e.card < n ∧ n < (e.card + C) ^ 2) ∧
      ∀ x y : Fin n, x ≠ y → ∃! e, e ∈ H ∧ x ∈ e ∧ y ∈ e
  ) →
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∃ H : Finset (Finset (Fin n)), H.IsPairwiseBalancedDesign ∧
      ∀ e ∈ H, e.card < n ∧ Real.sqrt n - C < e.card

def H2 : Prop :=
  ∃ C N : ℕ, 1 ≤ C ∧ ∀ n : ℕ, N ≤ n →
    ∃ H : Finset (Finset (Fin n)),
      (∀ e ∈ H, 2 ≤ e.card ∧ e.card < n ∧ n < (e.card + C) ^ 2) ∧
      ∀ x y : Fin n, x ≠ y → ∃! e, e ∈ H ∧ x ∈ e ∧ y ∈ e

theorem main : H1 → H2 → type_of% @Erdos665.erdos_665 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos665_erdos_665_R1
