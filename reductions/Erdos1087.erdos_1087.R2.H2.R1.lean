import OMAReductions.R_Erdos1087_erdos_1087_R2

-- Reduction Erdos1087.erdos_1087.R2.H2.R1 of step Erdos1087.erdos_1087.R2.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Integer-Power & `P.card < 3` Discharge Reduction of Erdős Problem 1087 (`R2.H2.R1`)

Reduces `OMA.R_Erdos1087_erdos_1087_R2.H2` (the open Erdős–Purdy isosceles triangle problem
`I(P) ≤ C * |P| ^ (2 + ε)`) completely out of `ℝ`, `Real.rpow`, `C : ℝ`, and `ε > 0`, while
unconditionally discharging `P.card < 3` (where `P.powersetCard 3 = ∅`): it suffices that for
every integer `m ≥ 1`, there exists `C ≥ 1` such that every `P : Finset ℝ²` with `3 ≤ P.card`
satisfies `((P.powersetCard 3).filter HasRepeatedDistance).card ^ m ≤ C * P.card ^ (2 * m + 1)`.
-/

namespace OMA.R_Erdos1087_erdos_1087_R2_H2_R1

open Filter Asymptotics Finset Erdos1087
open scoped EuclideanGeometry Classical

def H1 : Prop :=
  (∀ m : ℕ, 1 ≤ m → ∃ C : ℕ, 1 ≤ C ∧ ∀ P : Finset ℝ², 3 ≤ P.card →
    ((P.powersetCard 3).filter HasRepeatedDistance).card ^ m ≤ C * P.card ^ (2 * m + 1)) →
  (
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ P : Finset ℝ²,
      (((P.powersetCard 3).filter HasRepeatedDistance).card : ℝ) ≤ C * (P.card : ℝ) ^ (2 + ε)
  )

def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ C : ℕ, 1 ≤ C ∧ ∀ P : Finset ℝ², 3 ≤ P.card →
    ((P.powersetCard 3).filter HasRepeatedDistance).card ^ m ≤ C * P.card ^ (2 * m + 1)

theorem main : H1 → H2 → OMA.R_Erdos1087_erdos_1087_R2.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos1087_erdos_1087_R2_H2_R1
