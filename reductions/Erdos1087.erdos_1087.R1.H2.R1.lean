import OMAReductions.R_Erdos1087_erdos_1087_R1

-- Reduction Erdos1087.erdos_1087.R1.H2.R1 of step Erdos1087.erdos_1087.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Integer-Power Reduction of Erdős Problem 1087 (`R1.H2.R1`)

Reduces `OMA.R_Erdos1087_erdos_1087_R1.H2` completely out of `ℝ`, `Real.rpow`, `=O[atTop]`,
`Filter.atTop`, and the real exponent `ε ∈ (0, 1 / 2)` into the pure-`ℕ` polynomial-power bound
`(f n) ^ m ≤ C * n ^ (3 * m + 1)` for every integer `m ≥ 3`, lifting back via `m = max 3 ⌈1 / ε⌉₊`
and `m`-th roots.
-/

namespace OMA.R_Erdos1087_erdos_1087_R1_H2_R1

open Filter Asymptotics Erdos1087

def H1 : Prop :=
  (∀ m : ℕ, 3 ≤ m → ∃ C N : ℕ, 1 ≤ C ∧ ∀ n : ℕ, N ≤ n →
    (f n) ^ m ≤ C * n ^ (3 * m + 1)) →
  (
    ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      (fun n : ℕ ↦ (f n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (3 + ε)
  )

def H2 : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∃ C N : ℕ, 1 ≤ C ∧ ∀ n : ℕ, N ≤ n →
    (f n) ^ m ≤ C * n ^ (3 * m + 1)

theorem main : H1 → H2 → OMA.R_Erdos1087_erdos_1087_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos1087_erdos_1087_R1_H2_R1
