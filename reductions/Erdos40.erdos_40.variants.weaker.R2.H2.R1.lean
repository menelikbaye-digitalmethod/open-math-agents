import OMAReductions.R_Erdos40_erdos_40_variants_weaker_R2
import Mathlib

-- Reduction Erdos40.erdos_40.variants.weaker.R2.H2.R1 of step Erdos40.erdos_40.variants.weaker.R2.H2
-- Credit: @PetrouilFan

/-!
# Filter-cardinality form of the pair-difference density step

The target hypothesis `H2` concludes a negation of a big-O comparison whose
right-hand side counts `A ∩ Icc 1 N` with `Set.ncard`. The parent reduction
exports the upstream-proved `card_prefixSet`, equating the cardinality of the
finset prefix `(Icc 1 N).filter (· ∈ A)` with that same set intersection.

`H1` states the step with the concluding big-O comparison written using the
filter cardinality `(Icc 1 N).filter (· ∈ A) : Finset ℕ).card`; this is the
genuine separable open core. `H2` is the upstream-proved transfer lemma. The
glue converts the filter-form conclusion of `H1` back to the set-form
conclusion of the target with `card_prefixSet`. Neither hypothesis restates the
target and neither depends on an answer.
-/

namespace OMA.R_Erdos40_erdos_40_variants_weaker_R2_H2_R1

open Classical
open AdditiveCombinatorics Filter Real Set
open scoped Topology

/-- Open core: the step with the concluding density comparison in filter-cardinality form. -/
def H1 : Prop :=
  ∀ g : ℕ, 3 ≤ g → ∀ A : Set ℕ, (∀ n, sumRep A n ≤ 2 * g) →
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
      ¬ ((fun N : ℕ ↦ √(N : ℝ)) =O[atTop]
        (fun N ↦ ((id (@Finset.filter ℕ (· ∈ (A : Set ℕ)) (fun x ↦ Classical.propDecidable _) (Finset.Icc 1 N))).card : ℝ)))

/-- Upstream-proved bridge (`R2.lean:1014 card_prefixSet`): the finset prefix
cardinality equals the set intersection ncard. -/
def H2 : Prop :=
  ∀ (A : Set ℕ) (N : ℕ),
    ((id (@Finset.filter ℕ (· ∈ (A : Set ℕ)) (fun x ↦ Classical.propDecidable _) (Finset.Icc 1 N))).card) =
      (A ∩ Icc 1 N).ncard

theorem main : H1 → H2 → OMA.R_Erdos40_erdos_40_variants_weaker_R2.H2 := by
  intro hH1 hcard g hg A hcap hshift hpair hL
  intro hbig
  apply hH1 g hg A hcap hshift hpair hL
  convert hbig using 1
  ext N
  exact congrArg (fun k : ℕ => (k : ℝ)) (hcard A N)

end OMA.R_Erdos40_erdos_40_variants_weaker_R2_H2_R1
