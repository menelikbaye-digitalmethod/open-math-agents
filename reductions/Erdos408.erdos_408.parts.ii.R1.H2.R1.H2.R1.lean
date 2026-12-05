import OMAReductions.R_Erdos408_erdos_408_parts_ii_R1_H2_R1

-- Reduction Erdos408.erdos_408.parts.ii.R1.H2.R1.H2.R1 of step Erdos408.erdos_408.parts.ii.R1.H2.R1.H2
-- Credit: @Oceanswave

/-!
# Discretized Cleared-Denominator Prime-Variance Reduction of Erdős Problem 408 (`R1.H2.R1.H2.R1`)

Reduces the 3rd-level weighted prime-variance step `OMA.R_Erdos408_erdos_408_parts_ii_R1_H2_R1.H2`
completely out of continuous `x : ℝ`, `B : ℝ`, `Filter.atTop`, `Nat.floor`, and division by
`Real.log (Real.log x) ^ 5` into the discrete integer-constant bound
`(∑ p ∈ Nat.primesLE n, w p * (r p - μ) ^ 2) * Real.log (Real.log n) ^ 5 ≤ M * Real.log n`
for all `n ≥ N` (`16 ≤ N`). In `H1`, for `n = ⌊x⌋₊ ≥ 16`, `x < n + 1 ≤ n ^ 2` gives
`Real.log (Real.log x) ≤ 2 * Real.log (Real.log n)`, hence `B = 32 * M` works for all `x ≥ N`.
-/

namespace OMA.R_Erdos408_erdos_408_parts_ii_R1_H2_R1_H2_R1

open Filter Finset
open scoped Topology

def H1 : Prop :=
  (let r := fun p : ℕ => ((if p = 2 then 1 else Erdos408.f p - 1 : ℕ) : ℝ) / Real.log p
   let w := fun p : ℕ => Real.log p / ((p : ℝ) - 1)
   ∃ M N : ℕ, 16 ≤ N ∧ ∀ n : ℕ, N ≤ n →
     let s := Nat.primesLE n
     let μ := (∑ p ∈ s, w p * r p) / ∑ p ∈ s, w p
     (∑ p ∈ s, w p * (r p - μ) ^ 2) * Real.log (Real.log (n : ℝ)) ^ 5 ≤
       (M : ℝ) * Real.log (n : ℝ)) →
  (
    let r := fun p : ℕ => ((if p = 2 then 1 else Erdos408.f p - 1 : ℕ) : ℝ) / Real.log p
    let w := fun p : ℕ => Real.log p / ((p : ℝ) - 1)
    ∃ B : ℝ, ∀ᶠ x : ℝ in atTop,
      let s := Nat.primesLE ⌊x⌋₊
      let μ := (∑ p ∈ s, w p * r p) / ∑ p ∈ s, w p
      (∑ p ∈ s, w p * (r p - μ) ^ 2) ≤ B * Real.log x / Real.log (Real.log x) ^ 5
  )

def H2 : Prop :=
  let r := fun p : ℕ => ((if p = 2 then 1 else Erdos408.f p - 1 : ℕ) : ℝ) / Real.log p
  let w := fun p : ℕ => Real.log p / ((p : ℝ) - 1)
  ∃ M N : ℕ, 16 ≤ N ∧ ∀ n : ℕ, N ≤ n →
    let s := Nat.primesLE n
    let μ := (∑ p ∈ s, w p * r p) / ∑ p ∈ s, w p
    (∑ p ∈ s, w p * (r p - μ) ^ 2) * Real.log (Real.log (n : ℝ)) ^ 5 ≤
      (M : ℝ) * Real.log (n : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos408_erdos_408_parts_ii_R1_H2_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos408_erdos_408_parts_ii_R1_H2_R1_H2_R1
