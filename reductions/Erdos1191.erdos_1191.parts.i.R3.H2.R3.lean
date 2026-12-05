import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R3
import Mathlib

-- Reduction Erdos1191.erdos_1191.parts.i.R3.H2.R3 of step Erdos1191.erdos_1191.parts.i.R3.H2
-- Credit: @PetrouilFan

/-!
# Set-cardinality form of the threshold-doubling step

The step is the decrement step: if a dyadic threshold a is attainable at
arbitrarily late scales, then so is 2 * a.  Attainability is written with the
finset filter cardinality of S up to 2^j.  The same notion can be written with
the cardinality of the set intersection of S with Icc 1 (2^j); the two forms
are linked by the upstream-proved `prefix_filter_card` of the merged parent
reduction (R3.lean:51).

H1 states the decrement step in that set-intersection form, which is the
genuine separable open core: it asks for a uniform horizon K for every tail J,
with the doubling concluded from the set-form attainability of a.  H2 is the
upstream-proved transfer lemma between the two cardinalities.  The glue
converts the filter-form premise of the target into the set-form premise of H1
and converts the set-form conclusion back to filter form, using H2 in both
directions.  Neither hypothesis restates the target and neither depends on an
answer.
-/

namespace OMA.R_Erdos1191_erdos_1191_parts_i_R3_H2_R3

open Filter Set

/-- Open core: the threshold-doubling step in its set-intersection form. -/
def H1 : Prop :=
  ∀ a : ℕ,
    (∀ J : ℕ, ∃ K ≥ J, ∀ S : Finset ℕ,
      (S : Set ℕ) ⊆ Icc 1 (2 ^ K) → IsSidon (S : Set ℕ) →
        ∃ j ∈ Finset.Icc J K,
          a * ((S : Set ℕ) ∩ Icc 1 (2 ^ j)).ncard ^ 2 * j ≤ 512 * 2 ^ j) →
    (∀ J : ℕ, ∃ K ≥ J, ∀ S : Finset ℕ,
      (S : Set ℕ) ⊆ Icc 1 (2 ^ K) → IsSidon (S : Set ℕ) →
        ∃ j ∈ Finset.Icc J K,
          (2 * a) * ((S : Set ℕ) ∩ Icc 1 (2 ^ j)).ncard ^ 2 * j ≤ 512 * 2 ^ j)

/-- Upstream-proved bridge (R3.lean:51 `prefix_filter_card`): the filter count
up to x equals the cardinality of the intersection with Icc 1 x. -/
def H2 : Prop :=
  ∀ (S : Finset ℕ), (∀ a ∈ S, 1 ≤ a) → ∀ x : ℕ,
    (S.filter (· ≤ x)).card = ((S : Set ℕ) ∩ Icc 1 x).ncard

theorem main : H1 → H2 → OMA.R_Erdos1191_erdos_1191_parts_i_R3.H2 := by
  intro hSet hcard a hAtt J
  have hAttSet :
      ∀ J : ℕ, ∃ K ≥ J, ∀ S : Finset ℕ,
        (S : Set ℕ) ⊆ Icc 1 (2 ^ K) → IsSidon (S : Set ℕ) →
          ∃ j ∈ Finset.Icc J K,
            a * ((S : Set ℕ) ∩ Icc 1 (2 ^ j)).ncard ^ 2 * j ≤ 512 * 2 ^ j := by
    intro J
    obtain ⟨K, hJK, hK⟩ := hAtt J
    refine ⟨K, hJK, ?_⟩
    intro S hsub hsid
    obtain ⟨j, hj, hc⟩ := hK S hsub hsid
    refine ⟨j, hj, ?_⟩
    have hS1 : ∀ x ∈ S, 1 ≤ x := fun x hx => (hsub hx).1
    simpa [hcard S hS1 (2 ^ j)] using hc
  obtain ⟨K, hJK, hK⟩ := hSet a hAttSet J
  refine ⟨K, hJK, ?_⟩
  intro S hsub hsid
  obtain ⟨j, hj, hc⟩ := hK S hsub hsid
  refine ⟨j, hj, ?_⟩
  have hS1 : ∀ x ∈ S, 1 ≤ x := fun x hx => (hsub hx).1
  simpa [hcard S hS1 (2 ^ j)] using hc

end OMA.R_Erdos1191_erdos_1191_parts_i_R3_H2_R3
