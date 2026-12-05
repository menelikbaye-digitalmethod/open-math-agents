import OMAReductions.R_Erdos40_erdos_40_variants_weaker_R2
import Mathlib

-- Reduction Erdos40.erdos_40.variants.weaker.R2.H1.R1 of step Erdos40.erdos_40.variants.weaker.R2.H1
-- Credit: @PetrouilFan

/-!
# Set-cardinality form of the four-representation prefix step

The target hypothesis `H1` of the parent contains, in its four-representation
prefix certificate, the finset filter cardinality
`((Finset.Icc 1 (2 * M * P)).filter (fun n ↦ sumRep A n = 4)).card`.
That count can be written as the cardinality of the intersection of the set
`{n | sumRep A n = 4}` with `Icc 1 (2 * M * P)`; the transfer is proved outright
by the upstream-proved `card_prefixSet` of the merged parent reduction
(R2.lean:1014).

`H1` below states the step with that certificate written in set-cardinality
form; it is the genuine separable open core and asks for no answer. `H2` is the
upstream-proved transfer lemma. The glue converts the filter-form certificate
of the target into set form with `H2` before applying `H1`. Neither hypothesis
restates the target and neither depends on an answer.
-/

namespace OMA.R_Erdos40_erdos_40_variants_weaker_R2_H1_R1

open AdditiveCombinatorics Filter Real Set
open scoped Topology
open Classical

/-- Open core: the four-representation prefix step written with the set-cardinality
of the four-representation set. -/
def H1 : Prop :=
  ∀ A : Set ℕ, (∀ n, sumRep A n ≤ 4) →
      (∀ d : ℕ, 0 < d →
        ¬ ((fun N : ℕ ↦ √(N : ℝ)) =O[atTop]
          (fun N ↦ (({x | x ∈ A ∧ x + d ∈ A} ∩ Icc 1 N).ncard : ℝ)))) →
      (∃ K₀ m₀ : ℕ, 0 < K₀ ∧ ∀ m : ℕ, m₀ ≤ m →
        ∃ d : ℕ, 0 < d ∧ d < 2 ^ m ∧
          m ≤ K₀ * ({x | x ∈ A ∧ x + d ∈ A} ∩ Icc 1 (2 ^ (2 * m))).ncard) →
      (∀ L : ℕ, ∃ K M P₀ : ℕ, 0 < K ∧ 1 ≤ M ∧ ∀ P ≥ P₀,
        P ≤ K * ((Finset.Ico 1 P).filter (fun d ↦ L ≤
          ((((Finset.Icc 1 (M * P)).filter (· ∈ A)) ×ˢ ((Finset.Icc 1 (M * P)).filter (· ∈ A))).filter
            (fun p ↦ p.2 < p.1 ∧ p.1 - p.2 = d)).card)).card) →
      (∃ C M P₀ : ℕ, 0 < C ∧ 1 ≤ M ∧ ∀ P ≥ P₀,
        P ≤ C * ({n | sumRep A n = 4} ∩ Icc 1 (2 * M * P)).ncard) →
      ¬ ((fun N : ℕ ↦ √(N : ℝ)) =O[atTop] (fun N ↦ ((A ∩ Icc 1 N).ncard : ℝ)))

/-- Upstream-proved bridge (R2.lean:1014 `card_prefixSet`): the filter count on
`Icc 1 N` equals the cardinality of the intersection with `Icc 1 N`. -/
def H2 : Prop :=
  ∀ (B : Set ℕ) (N : ℕ),
    ((Finset.Icc 1 N).filter (fun n ↦ n ∈ B)).card = (B ∩ Icc 1 N).ncard

theorem main : H1 → H2 → OMA.R_Erdos40_erdos_40_variants_weaker_R2.H1 := by
  intro hSet hBridge A hcap hshift hlog hpop hprefix
  apply hSet A hcap hshift hlog hpop
  obtain ⟨C, M, P₀, hC, hM, hP⟩ := hprefix
  refine ⟨C, M, P₀, hC, hM, ?_⟩
  intro P hPP
  have h := hP P hPP
  rw [← hBridge {n | sumRep A n = 4} (2 * M * P)]
  simpa only [Set.mem_setOf_eq] using h

end OMA.R_Erdos40_erdos_40_variants_weaker_R2_H1_R1
