import OMAReductions.R_Erdos60_erdos_60_variants_two_copies_R1
import Mathlib

-- Reduction Erdos60.erdos_60.variants.two_copies.R1.H1.R1 of step Erdos60.erdos_60.variants.two_copies.R1.H1
-- Credit: @PetrouilFan

/-!
# Set-cardinality form of the two-copies structural step

The target hypothesis counts the oriented three-edge paths between a fixed
missing edge's endpoints with the finset cardinality
`(Finset.univ.filter fun p => F.Adj u p.1 ∧ F.Adj p.1 p.2 ∧ F.Adj p.2 v).card`.
That same count can be written as the cardinality of the corresponding set of
paths; the two forms are linked by the upstream-proved `ncard_eq_filter_card`
of the merged parent reduction (R1.lean:33).

`H1` states the step in that set-cardinality form; it is the genuine separable
open core (a missing edge of an extremal four-cycle-free graph has at least two
oriented paths between its endpoints). `H2` is the upstream-proved transfer
lemma between set ncard and filter card. The glue converts the set-form
conclusion of `H1` back to the filter form of the target with `H2`. Neither
hypothesis restates the target and neither depends on an answer.
-/

namespace OMA.R_Erdos60_erdos_60_variants_two_copies_R1_H1_R1

open SimpleGraph Filter Set

/-- Open core: the structural step written with set-cardinality of the path set. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ (F : SimpleGraph (Fin n)) [DecidableRel F.Adj],
    (cycleGraph 4).Free F → F.edgeSet.ncard = extremalNumber n (cycleGraph 4) →
    ∀ u v : Fin n, u ≠ v → ¬ F.Adj u v →
      2 ≤ ({p : Fin n × Fin n | F.Adj u p.1 ∧ F.Adj p.1 p.2 ∧ F.Adj p.2 v} : Set (Fin n × Fin n)).ncard

/-- Upstream-proved bridge (R1.lean:33 `ncard_eq_filter_card`): the set ncard
of a predicate equals the cardinality of its univ filter. -/
def H2 : Prop :=
  ∀ (n : ℕ) (F : SimpleGraph (Fin n)) [DecidableRel F.Adj] (u v : Fin n),
    ({p : Fin n × Fin n | F.Adj u p.1 ∧ F.Adj p.1 p.2 ∧ F.Adj p.2 v} : Set (Fin n × Fin n)).ncard =
      (Finset.univ.filter fun p : Fin n × Fin n => F.Adj u p.1 ∧ F.Adj p.1 p.2 ∧ F.Adj p.2 v).card

theorem main : H1 → H2 → OMA.R_Erdos60_erdos_60_variants_two_copies_R1.H1 := by
  intro hOpen hBridge
  filter_upwards [hOpen] with n hn
  intro F inst hfree hedge u v huv hneq
  letI := inst
  have hs := hn F hfree hedge u v huv hneq
  simpa [hBridge n F u v] using hs

end OMA.R_Erdos60_erdos_60_variants_two_copies_R1_H1_R1
