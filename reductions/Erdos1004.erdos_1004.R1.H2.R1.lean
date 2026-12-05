import OMAReductions.R_Erdos1004_erdos_1004_R1

-- Reduction Erdos1004.erdos_1004.R1.H2.R1 of step Erdos1004.erdos_1004.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Totient-Collision-Free & `Filter`/`Set`-Free Reduction of Erdős Problem 1004 (`R1.H2.R1`)

Reduces `OMA.R_Erdos1004_erdos_1004_R1.H2` completely out of `Filter.atTop`, `Set.Icc`, `Set.InjOn`,
and `Erdos1004.IsDistinctTotientRun`, discharging `d = 1` (via `k ^ 1 ≤ k ^ 2`): for every `d ≥ 2`,
there exists `K0` such that for all `k ≥ K0`, some `n ≤ 2 ^ k` satisfies
`∀ i j, i < j → j < k ^ d → Nat.totient (n + i + 1) ≠ Nat.totient (n + j + 1)`.
-/

namespace OMA.R_Erdos1004_erdos_1004_R1_H2_R1

open Filter
open scoped Classical

def H1 : Prop :=
  (∀ d : ℕ, 2 ≤ d → ∃ K0 : ℕ, ∀ k : ℕ, K0 ≤ k →
    ∃ n ≤ 2 ^ k, ∀ i j : ℕ, i < j → j < k ^ d →
      Nat.totient (n + i + 1) ≠ Nat.totient (n + j + 1)) →
  (
    ∀ d : ℕ, 1 ≤ d → ∀ᶠ k : ℕ in atTop,
      ∃ n ≤ 2 ^ k, Erdos1004.IsDistinctTotientRun n (k ^ d)
  )

def H2 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ K0 : ℕ, ∀ k : ℕ, K0 ≤ k →
    ∃ n ≤ 2 ^ k, ∀ i j : ℕ, i < j → j < k ^ d →
      Nat.totient (n + i + 1) ≠ Nat.totient (n + j + 1)

theorem main : H1 → H2 → OMA.R_Erdos1004_erdos_1004_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos1004_erdos_1004_R1_H2_R1
