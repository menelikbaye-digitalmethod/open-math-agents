import OMAReductions.R_Erdos560_erdos_560_variants_conlon_fox_wigderson_R1

-- Reduction Erdos560.erdos_560.variants.conlon_fox_wigderson.R1.H2.R1 of step Erdos560.erdos_560.variants.conlon_fox_wigderson.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Reduction of Erdős Problem 560 (Conlon–Fox–Wigderson Lower Bound, `R1.H2.R1`)

Reduces `OMA.R_Erdos560_erdos_560_variants_conlon_fox_wigderson_R1.H2` completely out of
`=O[atTop]`, `ℝ`, and `Filter.atTop` into the pure-`ℕ` inequality
`n ^ 3 * 2 ^ n ≤ C * sizeRamsey (completeBipartiteGraph (Fin n) (Fin n)) (completeBipartiteGraph (Fin n) (Fin n))`
for all sufficiently large `n`.
-/

namespace OMA.R_Erdos560_erdos_560_variants_conlon_fox_wigderson_R1_H2_R1

open Filter Asymptotics SimpleGraph

def H1 : Prop :=
  (∃ C N : ℕ, 1 ≤ C ∧ ∀ n : ℕ, N ≤ n →
    n ^ 3 * 2 ^ n ≤ C * sizeRamsey (completeBipartiteGraph (Fin n) (Fin n))
      (completeBipartiteGraph (Fin n) (Fin n))) →
  (
    (fun n : ℕ ↦ (n : ℝ) ^ 3 * 2 ^ n) =O[atTop]
      (fun n : ℕ ↦ ((sizeRamsey (completeBipartiteGraph (Fin n) (Fin n))
        (completeBipartiteGraph (Fin n) (Fin n)) : ℕ) : ℝ))
  )

def H2 : Prop :=
  ∃ C N : ℕ, 1 ≤ C ∧ ∀ n : ℕ, N ≤ n →
    n ^ 3 * 2 ^ n ≤ C * sizeRamsey (completeBipartiteGraph (Fin n) (Fin n))
      (completeBipartiteGraph (Fin n) (Fin n))

theorem main : H1 → H2 → OMA.R_Erdos560_erdos_560_variants_conlon_fox_wigderson_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos560_erdos_560_variants_conlon_fox_wigderson_R1_H2_R1
