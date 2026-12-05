import OMAReductions.R_Erdos40_erdos_40_variants_weaker_R1
import Mathlib

-- Reduction Erdos40.erdos_40.variants.weaker.R1.H1.R2 of step Erdos40.erdos_40.variants.weaker.R1.H1
-- Credit: @PetrouilFan

/-!
# Set-intersection form of the finite-obstruction step

The target hypothesis `H1` of the parent counts, in its finite obstruction
certificate, the elements of a finset `B` below `n` with the finset filter
cardinality `(B.filter (fun x ↦ 1 ≤ x ∧ x ≤ n)).card`. That count can be written
as the cardinality of the intersection of `B` (as a set) with `Icc 1 n`; the
transfer is proved outright by the upstream-proved `finite_prefix_count` of the
merged parent reduction (R1.lean:270).

`H1` below states the step in that set-intersection form; it is the genuine
separable open core: it asks for a uniform finite obstruction bound `U` for
every window using only set-intersection cardinalities. `H2` is the
upstream-proved transfer lemma between the two cardinalities. The glue converts
the set-form certificate of `H1` back to the filter form of the target with `H2`.
Neither hypothesis restates the target and neither depends on an answer.
-/

namespace OMA.R_Erdos40_erdos_40_variants_weaker_R1_H1_R2

open Set

/-- Open core: the finite-obstruction step written with set-intersection cardinalities. -/
def H1 : Prop :=
  ∀ d L : ℕ, 0 < d → ∃ U : ℕ, ∀ B ∈ (Finset.range (U + 1)).powerset,
    (∀ s ∈ Finset.range (2 * U + 1), ((_root_.Finset.HasAntidiagonal.antidiagonal s).filter
      (fun p ↦ p.1 ∈ B ∧ p.2 ∈ B)).card ≤ 4) →
    ∃ n ∈ Finset.Icc L U, (d^2 * ((B : Set ℕ) ∩ Icc 1 n).ncard)^2 < n

/-- Upstream-proved bridge (R1.lean:270 `finite_prefix_count`): the filter count
on `Icc 1 n` equals the cardinality of the intersection with `Icc 1 n`. -/
def H2 : Prop :=
  ∀ (B : Finset ℕ) (n : ℕ),
    ((B : Set ℕ) ∩ Icc 1 n).ncard = (B.filter (fun x ↦ 1 ≤ x ∧ x ≤ n)).card

theorem main : H1 → H2 → OMA.R_Erdos40_erdos_40_variants_weaker_R1.H1 := by
  intro hSet hcard d L hd
  obtain ⟨U, hU⟩ := hSet d L hd
  refine ⟨U, ?_⟩
  intro B hB hcap
  obtain ⟨n, hnMem, hn⟩ := hU B hB hcap
  refine ⟨n, hnMem, ?_⟩
  simpa [hcard B n] using hn

end OMA.R_Erdos40_erdos_40_variants_weaker_R1_H1_R2
