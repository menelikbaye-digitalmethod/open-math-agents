import FormalConjectures.ErdosProblems.«5»
import Mathlib

-- Reduction Erdos5.erdos_5.variants.hildebrand_maier_measure.R3 of Erdős Problem 5 — hildebrand maier measure
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
A route to the measure form of Hildebrand–Maier through the nine-shift theorem of
Banks–Freiberg–Maynard [BFM16, Theorem 1.1], which is the statement of the sibling problem
`Erdos5.erdos_5.variants.banks_freiberg_maynard`.

`H1` is that nine-shift theorem: for nine nonnegative increasing shifts, some difference of
two of them is a limit point of the normalised prime gaps.

`H2` is the elementary packing argument: if the limit point set occupies less than `T/8 - ε`
of `[0,T]`, one can choose nine points of `[0,T]` whose pairwise differences all avoid it.
This is the greedy argument of [BFM16, Corollary 1.2], formalised for a finite mesh with
`ε` slack.

`main` combines them: the nine differences of `H2` cannot all avoid the limit point set by
`H1`, so `λ([0,T] ∩ S) ≥ T/8` for all `T > 0`, which gives the Hildebrand–Maier linear
lower bound with constant `1/16` (the factor two covers any slack in the packing).
-/

namespace OMA.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R3

open Filter MeasureTheory Real Set Erdos5
open scoped Topology

/-- The nine-shift theorem of Banks–Freiberg–Maynard, Theorem 1.1: some difference of nine
nonnegative increasing shifts is a limit point of the normalised prime gaps. -/
def H1 : Prop := ∀ β : Fin 9 → ℝ, (∀ i, 0 ≤ β i) → Monotone β →
  ∃ i j, i < j ∧ β j - β i ∈ limitPointSet

/-- Packing nine points above a short complement. If the limit point set has measure less
than `T/8 - ε` inside `[0,T]`, then nine strictly increasing points of `[0,T]` exist whose
pairwise differences all avoid it. -/
def H2 : Prop := ∀ T : ℝ, 0 < T → ∀ ε : ℝ, 0 < ε →
  volume.real (limitPointSet ∩ Icc 0 T) < T/8 - ε →
    ∃ β : Fin 9 → ℝ, (∀ i, β i ∈ Icc (0 : ℝ) T) ∧ StrictMono β ∧
      ∀ i j, i < j → β j - β i ∉ limitPointSet

theorem main : H1 → H2 → type_of% @Erdos5.erdos_5.variants.hildebrand_maier_measure := by
  intro hnine hpack
  refine ⟨1/16, by norm_num, ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  let S := limitPointSet ∩ Icc 0 T
  have hS : volume S ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_right
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  apply (ENNReal.ofReal_le_iff_le_toReal hS).2
  change (1/16 : ℝ) * T ≤ volume.real S
  by_contra hcon
  have hshort : volume.real S < T/8 - T/16 := by
    have := not_le.mp hcon
    linarith
  obtain ⟨β, hβ, hstrict, havoid⟩ := hpack T hT (T/16) (by positivity) hshort
  obtain ⟨i, j, hij, hmem⟩ := hnine β (fun i => (hβ i).1) hstrict.monotone
  exact (havoid i j hij) hmem

end OMA.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R3
