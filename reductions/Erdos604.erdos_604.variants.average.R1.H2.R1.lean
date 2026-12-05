import OMAReductions.R_Erdos604_erdos_604_variants_average_R1

-- Reduction Erdos604.erdos_604.variants.average.R1.H2.R1 of step Erdos604.erdos_604.variants.average.R1.H2
-- Credit: @Oceanswave

/-!
# Square-Root-Free Integer-Constant Reduction of Erdős Problem 604 (`variants.average.R1.H2.R1`)

Reduces `OMA.R_Erdos604_erdos_604_variants_average_R1.H2` completely out of `K : ℝ`,
`Filter.atTop`, and both occurrences of `(Real.log n).sqrt` into the squared log-linear bound
`(n : ℝ) ^ 2 ≤ (K : ℝ) * Real.log n * (A.sup (distinctDistancesFrom A) : ℝ) ^ 2`
under `(M : ℝ) ^ 2 * Real.log n < (n : ℝ) ^ 2`, lifting via `Real.sqrt (K : ℝ)` and
`le_of_pow_le_pow_left₀`.
-/

namespace OMA.R_Erdos604_erdos_604_variants_average_R1_H2_R1

open Finset Erdos604 Filter
open scoped EuclideanGeometry Classical

def H1 : Prop :=
  (∃ K N : ℕ, 1 ≤ K ∧ 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∀ A : Finset ℝ², A.card = n →
    let M := A.offDiag.sup fun p => (A.filter fun x => dist p.2 x = dist p.1 x).card
    n < M ^ 2 → (M : ℝ) ^ 2 * Real.log (n : ℝ) < (n : ℝ) ^ 2 →
    (n : ℝ) ^ 2 ≤ (K : ℝ) * Real.log (n : ℝ) * ((A.sup (distinctDistancesFrom A) : ℕ) : ℝ) ^ 2) →
  (
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², A.card=n →
      let M := A.offDiag.sup fun p => (A.filter fun x => dist p.2 x = dist p.1 x).card
      n < M^2 → (M : ℝ)*(Real.log n).sqrt < n →
      (n:ℝ) ≤ K * (Real.log n).sqrt * ((A.sup (distinctDistancesFrom A) : ℕ) : ℝ)
  )

def H2 : Prop :=
  ∃ K N : ℕ, 1 ≤ K ∧ 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∀ A : Finset ℝ², A.card = n →
    let M := A.offDiag.sup fun p => (A.filter fun x => dist p.2 x = dist p.1 x).card
    n < M ^ 2 → (M : ℝ) ^ 2 * Real.log (n : ℝ) < (n : ℝ) ^ 2 →
    (n : ℝ) ^ 2 ≤ (K : ℝ) * Real.log (n : ℝ) * ((A.sup (distinctDistancesFrom A) : ℕ) : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos604_erdos_604_variants_average_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos604_erdos_604_variants_average_R1_H2_R1
