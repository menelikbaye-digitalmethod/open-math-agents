import OMAReductions.R_Erdos572_erdos_572_R1

-- Reduction Erdos572.erdos_572.R1.H3.R1 of step Erdos572.erdos_572.R1.H3
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Integer-Power Reduction of Erdős Problem 572 (`R1.H3.R1`)

Reduces `OMA.R_Erdos572_erdos_572_R1.H3` (the open even-cycle Turán lower bound
`ex(n; C_{2k}) ≫ n ^ (1 + 1 / k)` for `k = 4` or `k ≥ 6`) completely out of `∃ c > 0`, `ℝ`,
`Real.rpow`, and `Filter.atTop` into the pure-`ℕ` polynomial-power bound
`n ^ (k + 1) ≤ C * (SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph (2 * k))) ^ k`,
lifting back with `c = 1 / C` via `k`-th roots.
-/

namespace OMA.R_Erdos572_erdos_572_R1_H3_R1

open Filter

def H1 : Prop :=
  (∀ k : ℕ, (k = 4 ∨ 6 ≤ k) → ∃ C N : ℕ, 1 ≤ C ∧ ∀ n : ℕ, N ≤ n →
    n ^ (k + 1) ≤ C * (SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph (2 * k))) ^ k) →
  (
    ∀ k : ℕ, (k = 4 ∨ 6 ≤ k) → ∃ c > (0 : ℝ), ∀ᶠ (n : ℕ) in atTop,
      c * (n : ℝ) ^ (1 + 1 / (k : ℝ)) ≤
        (SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph (2 * k)) : ℝ)
  )

def H2 : Prop :=
  ∀ k : ℕ, (k = 4 ∨ 6 ≤ k) → ∃ C N : ℕ, 1 ≤ C ∧ ∀ n : ℕ, N ≤ n →
    n ^ (k + 1) ≤ C * (SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph (2 * k))) ^ k

theorem main : H1 → H2 → OMA.R_Erdos572_erdos_572_R1.H3 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos572_erdos_572_R1_H3_R1
