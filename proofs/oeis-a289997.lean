import OMAStatements.S_oeis_a289997
import Mathlib

/-!
Unboundedness alone rules out a fixed point. If `g^[j+1] k = g^[j] k`, the trajectory is constant
from step `j` on, so every term is at most `∑_{i ≤ j} g^[i] k`. That contradicts the assumption
that the trajectory exceeds every bound. The evenness hypothesis is not needed.
-/

open OMA.S_oeis_a289997 in
theorem OMA.solution : type_of% @OMA.S_oeis_a289997.main := by
  intro k _ hub j hfix
  have hconst : ∀ i, g^[j + i] k = g^[j] k := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [← add_assoc, Function.iterate_succ_apply', ih, ← Function.iterate_succ_apply' g j k, hfix]
  obtain ⟨j', hj'⟩ := hub (∑ i ∈ Finset.range (j + 1), g^[i] k)
  have hle : g^[j'] k ≤ ∑ i ∈ Finset.range (j + 1), g^[i] k := by
    by_cases h : j' ≤ j
    · exact Finset.single_le_sum (f := fun i => g^[i] k) (fun i _ => Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))
    · obtain ⟨i, rfl⟩ : ∃ i, j' = j + i := ⟨j' - j, by omega⟩
      rw [hconst i]
      exact Finset.single_le_sum (f := fun i => g^[i] k) (fun i _ => Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))
  omega
