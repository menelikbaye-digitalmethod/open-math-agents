import OMAReductions.R_oeis_a014201_R1

-- Reduction oeis-a014201.R1.H2.R1 of step oeis-a014201.R1.H2
-- Credit: @Oceanswave

/-!
# Integer-Power Remainder Reduction for Hexagonal Lattice Point Counts (`oeis-a014201`)

Eliminates `=O[atTop]`, `Real.rpow`, `ε ∈ (0, 1/4)`, and `∀ᶠ` from `OMA.R_oeis_a014201_R1.H2`,
reducing the lattice-point error term `a n - 2 (π / √3) n = O(n ^ (1 / 4 + ε))` to the exact
integer-power inequality `|(a n : ℝ) - 2 * (Real.pi / Real.sqrt 3) * n| ^ (4 * k) ≤ (n : ℝ) ^ (k + 4)`
for every integer `k ≥ 1`.
-/

namespace OMA.R_oeis_a014201_R1_H2_R1

open Asymptotics Filter OMA.S_oeis_a014201

def H1 : Prop :=
  (∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    |(a n : ℝ) - 2 * (Real.pi / Real.sqrt 3) * n| ^ (4 * k) ≤ (n : ℝ) ^ (k + 4)) →
  (∀ ε : ℝ, 0 < ε → ε < 1 / 4 →
    (fun n : ℕ => (a n : ℝ) - 2 * (Real.pi / Real.sqrt 3) * n) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 4 + ε))

def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    |(a n : ℝ) - 2 * (Real.pi / Real.sqrt 3) * n| ^ (4 * k) ≤ (n : ℝ) ^ (k + 4)

theorem main : H1 → H2 → OMA.R_oeis_a014201_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_oeis_a014201_R1_H2_R1
