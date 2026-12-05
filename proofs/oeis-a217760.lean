import OMAStatements.S_oeis_a217760
import Mathlib

/-!
# A217760: every nonnegative integer appears

Adapted from the merged proof of the sibling `oeis-a055170` (Sigrist's zero-count argument, by
Elia Yousf); only the order inside each (frequency, noun) pair differs. The noun 0 occurs exactly
once per added segment (all frequencies are positive), so stage n contains n + 1 zeros, and the
next segment then contains the frequency n + 1.
-/

namespace OMA.A217760H
open OMA.S_oeis_a217760

theorem nodup_eraseDups (l : List ℕ) : l.eraseDups.Nodup := by
  cases l with
  | nil => simp
  | cons x xs =>
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp [List.mem_eraseDups], nodup_eraseDups _⟩
termination_by l.length
decreasing_by simpa using Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem segment_zero_count {l : List ℕ} (h₀ : 0 ∈ l) :
    (nextSegment l).count 0 = 1 := by
  rw [nextSegment, List.count_flatMap]
  have hcount := List.count_flatMap (l := l.eraseDups) (f := fun x => [x]) (x := 0)
  rw [List.flatMap_singleton'] at hcount
  rw [← List.count_eq_one_of_mem (nodup_eraseDups l) (List.mem_eraseDups.mpr h₀), hcount]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  have hpositive : 0 < l.count x := List.count_pos_iff.mpr (List.mem_eraseDups.mp hx)
  simp [Function.comp_apply, List.count_cons, hpositive.ne']

theorem zero_count (n : ℕ) : (stage n).count 0 = n + 1 := by
  induction n with
  | zero => simp [stage]
  | succ n ih =>
    have h₀ : 0 ∈ stage n := List.count_pos_iff.mp (by omega)
    simp [stage, ih, segment_zero_count h₀, Nat.add_assoc]

theorem stage_covers (n : ℕ) : ∀ k ≤ n, k ∈ stage n := by
  induction n with
  | zero =>
    intro k hk
    simp [stage, Nat.eq_zero_of_le_zero hk]
  | succ n ih =>
    intro k hk
    rw [stage]
    rcases eq_or_lt_of_le hk with rfl | hlt
    · apply List.mem_append_right
      apply List.mem_flatMap.mpr
      refine ⟨0, List.mem_eraseDups.mpr (ih 0 (Nat.zero_le _)), ?_⟩
      simp [zero_count]
    · exact List.mem_append_left _ (ih k (Nat.le_of_lt_succ hlt))

end OMA.A217760H

theorem OMA.solution : type_of% @OMA.S_oeis_a217760.main :=
  fun k => ⟨k, OMA.A217760H.stage_covers k k le_rfl⟩
