import OMAReductions.R_Erdos643_erdos_643_parts_ii_R4

-- Reduction Erdos643.erdos_643.parts.ii.R4.H2.R1 of step Erdos643.erdos_643.parts.ii.R4.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Hypergraph 2-Core Cardinality Reduction of Erdős Problem 643 Part (ii) (`R4.H2.R1`)

Reduces `OMA.R_Erdos643_erdos_643_parts_ii_R4.H2` completely out of `ε : ℝ`, `Filter.atTop`,
and `ℝ` into the pure natural-number extremal 2-core bound
`m * (H.filter ...).card ≤ n.choose (t - 1)` for all `t ≥ 4`, `m ≥ 1`, and sufficiently large `n`.
-/

namespace OMA.R_Erdos643_erdos_643_parts_ii_R4_H2_R1

open Filter Asymptotics
open scoped Classical

def H1 : Prop :=
  (∀ t : ℕ, 4 ≤ t → ∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ H : Finset (Finset (Fin n)), (∀ e ∈ H, e.card = t) → ¬ H.HasRepeatedDisjointUnion →
      m * (H.filter fun e => ∀ p ∈ e.powersetCard (t - 1),
        2 ≤ (H.filter fun e' => p ⊆ e').card).card ≤ n.choose (t - 1)) →
  (
    ∀ t : ℕ, 4 ≤ t → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
      ∀ H : Finset (Finset (Fin n)), (∀ e ∈ H, e.card = t) → ¬ H.HasRepeatedDisjointUnion →
        ((H.filter fun e => ∀ p ∈ e.powersetCard (t - 1),
          2 ≤ (H.filter fun e' => p ⊆ e').card).card : ℝ) ≤ ε * (n.choose (t - 1) : ℝ)
  )

def H2 : Prop :=
  ∀ t : ℕ, 4 ≤ t → ∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ H : Finset (Finset (Fin n)), (∀ e ∈ H, e.card = t) → ¬ H.HasRepeatedDisjointUnion →
      m * (H.filter fun e => ∀ p ∈ e.powersetCard (t - 1),
        2 ≤ (H.filter fun e' => p ⊆ e').card).card ≤ n.choose (t - 1)

theorem main : H1 → H2 → OMA.R_Erdos643_erdos_643_parts_ii_R4.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos643_erdos_643_parts_ii_R4_H2_R1
