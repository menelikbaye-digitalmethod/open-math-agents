import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R2
import Mathlib

-- Reduction Erdos1191.erdos_1191.parts.i.R2.H1.R3 of step Erdos1191.erdos_1191.parts.i.R2.H1
-- Credit: @PetrouilFan

/-!
# Set-intersection form of the regular-regime step

The target hypothesis `H1` of the parent counts a Sidon set through dyadic
endpoints with the finset filter cardinality `(S.filter (· ≤ 2 ^ j)).card`,
both in the bounded-profile premise (with constant `C`) and in the conclusion
(with `d`). Both counts can be written as the cardinality of the intersection
of `S` (as a set) with `Icc 1 (2 ^ j)`; the transfer is proved outright from the
upstream-proved `prefix_filter_card` of the merged parent reduction
(R2.lean:55).

`H1` states the step in that set-intersection form; it is the genuine separable
open core: it asks for a uniform horizon `K` for every window `J`, concluding a
small-profile scale from the set-form bounded-profile premise. `H2` is the
upstream-proved transfer lemma between the two cardinalities. The glue converts
the filter-form premise into set form with `H2`, applies `H1`, and converts the
set-form conclusion back to filter form with `H2`. Neither hypothesis restates
the target and neither depends on an answer.
-/

namespace OMA.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3

open Set

/-- Open core: the regular-regime step written with set-intersection cardinalities. -/
def H1 : Prop :=
  ∀ d C J : ℕ, 0 < d → ∃ K ≥ J, ∀ S : Finset ℕ,
    (S : Set ℕ) ⊆ Set.Icc 1 (2 ^ K) → IsSidon (S : Set ℕ) →
    (∀ j ∈ Finset.Icc J K, ((S : Set ℕ) ∩ Icc 1 (2 ^ j)).ncard ^ 2 * j ≤ C * 2 ^ j) →
    ∃ j ∈ Finset.Icc J K, d * ((S : Set ℕ) ∩ Icc 1 (2 ^ j)).ncard ^ 2 * j ≤ 2 ^ j

/-- Upstream-proved bridge (R2.lean:55 `prefix_filter_card`): the filter count
up to x equals the cardinality of the intersection with Icc 1 x. -/
def H2 : Prop :=
  ∀ (S : Finset ℕ), (∀ a ∈ S, 1 ≤ a) → ∀ x : ℕ,
    (S.filter (· ≤ x)).card = ((S : Set ℕ) ∩ Icc 1 x).ncard

theorem main : H1 → H2 → OMA.R_Erdos1191_erdos_1191_parts_i_R2.H1 := by
  intro hSet hcard d C J hd
  obtain ⟨K, hJK, hK⟩ := hSet d C J hd
  refine ⟨K, hJK, ?_⟩
  intro S hsub hsid hreg
  have hS1 : ∀ a ∈ S, 1 ≤ a := fun a ha => (hsub ha).1
  have hregSet :
      ∀ j ∈ Finset.Icc J K, ((S : Set ℕ) ∩ Icc 1 (2 ^ j)).ncard ^ 2 * j ≤ C * 2 ^ j := by
    intro j hj
    simpa [hcard S hS1 (2 ^ j)] using hreg j hj
  obtain ⟨j, hj, hjc⟩ := hK S hsub hsid hregSet
  refine ⟨j, hj, ?_⟩
  simpa [hcard S hS1 (2 ^ j)] using hjc

end OMA.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3
