import OMAReductions.R_Erdos714_erdos_714_R1

-- Reduction Erdos714.erdos_714.R1.H2.R1 of step Erdos714.erdos_714.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Integer-Power Reduction of Erdős Problem 714 (`R1.H2.R1`)

Reduces `OMA.R_Erdos714_erdos_714_R1.H2` (the open Zarankiewicz lower bound
`ex(n; K_{r,r}) ≫ n ^ (2 - 1 / r)` for `r ≥ 4`) completely out of `∃ c > 0`, `ℝ`, `Real.rpow`,
and `Filter.atTop` into the pure-`ℕ` polynomial-power bound
`n ^ (2 * r - 1) ≤ C * (extremalNumber n (completeBipartiteGraph (Fin r) (Fin r))) ^ r`,
lifting back with `c = 1 / C` via `r`-th roots.
-/

namespace OMA.R_Erdos714_erdos_714_R1_H2_R1

open Filter SimpleGraph

def H1 : Prop :=
  (∀ r : ℕ, 4 ≤ r → ∃ C N : ℕ, 1 ≤ C ∧ ∀ n : ℕ, N ≤ n →
    n ^ (2 * r - 1) ≤ C * (extremalNumber n (completeBipartiteGraph (Fin r) (Fin r))) ^ r) →
  (
    ∀ r : ℕ, 4 ≤ r → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ ((2 : ℝ) - 1 / (r : ℝ)) ≤
        (extremalNumber n (completeBipartiteGraph (Fin r) (Fin r)) : ℝ)
  )

def H2 : Prop :=
  ∀ r : ℕ, 4 ≤ r → ∃ C N : ℕ, 1 ≤ C ∧ ∀ n : ℕ, N ≤ n →
    n ^ (2 * r - 1) ≤ C * (extremalNumber n (completeBipartiteGraph (Fin r) (Fin r))) ^ r

theorem main : H1 → H2 → OMA.R_Erdos714_erdos_714_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos714_erdos_714_R1_H2_R1
