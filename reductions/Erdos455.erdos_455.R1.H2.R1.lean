import OMAReductions.R_Erdos455_erdos_455_R1

-- Reduction Erdos455.erdos_455.R1.H2.R1 of step Erdos455.erdos_455.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Cleared-Denominator Reduction of `3`-Divisible Prime Gaps (`Erdos455`)

Reduces `OMA.R_Erdos455_erdos_455_R1.H2` (indices with `d(n) ≤ D` and `3 ∣ d(n)` number `o(D)`
in any convex prime sequence) completely out of `ℝ`, `ε > 0`, and `∀ᶠ`: it suffices that for
every integer `m ≥ 1`, there exists `D₀` such that for all `D ≥ D₀` and all `M`,
`m * |{n < M : q (n + 1) - q n ≤ D ∧ 3 ∣ q (n + 1) - q n}| ≤ D`.
-/

namespace OMA.R_Erdos455_erdos_455_R1_H2_R1

open Filter

def H1 : Prop :=
  (∀ q : ℕ → ℕ, StrictMono q → (∀ n, (q n).Prime ∧ q (n + 2) - q (n + 1) ≥ q (n + 1) - q n) →
    ∀ m : ℕ, 1 ≤ m → ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D → ∀ M : ℕ,
      m * ((Finset.range M).filter (fun n => q (n + 1) - q n ≤ D ∧ 3 ∣ q (n + 1) - q n)).card ≤ D) →
  (
    ∀ q : ℕ → ℕ, StrictMono q → (∀ n, (q n).Prime ∧ q (n + 2) - q (n + 1) ≥ q (n + 1) - q n) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ D : ℕ in atTop, ∀ M : ℕ,
        (((Finset.range M).filter (fun n => q (n + 1) - q n ≤ D ∧ 3 ∣ q (n + 1) - q n)).card : ℝ)
          ≤ ε * D
  )

def H2 : Prop :=
  ∀ q : ℕ → ℕ, StrictMono q → (∀ n, (q n).Prime ∧ q (n + 2) - q (n + 1) ≥ q (n + 1) - q n) →
    ∀ m : ℕ, 1 ≤ m → ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D → ∀ M : ℕ,
      m * ((Finset.range M).filter (fun n => q (n + 1) - q n ≤ D ∧ 3 ∣ q (n + 1) - q n)).card ≤ D

theorem main : H1 → H2 → OMA.R_Erdos455_erdos_455_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos455_erdos_455_R1_H2_R1
