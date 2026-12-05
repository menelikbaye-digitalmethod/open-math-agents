import OMAReductions.R_Erdos352_erdos_352_R1_H1_R1
import Mathlib

/-! Every translated near-target triangle in the rectangle must use a hole.
A given hole is charged at most once in each of the three vertex positions. -/

open Finset

theorem OMA.solution : OMA.R_Erdos352_erdos_352_R1_H1_R1.H4 := by
  classical
  intro m _ S avoids lo hi u v near
  let W := Icc lo hi
  let T := W.filter fun x => x+u ∈ W ∧ x+v ∈ W
  let bad := fun (w : ℤ × ℤ) => T.filter fun x => x+w ∉ S
  have inside (x) (hx : x ∈ T) : x ∈ W ∧ x+u ∈ W ∧ x+v ∈ W := mem_filter.mp hx
  have one (w : ℤ × ℤ) (hw : w=0 ∨ w=u ∨ w=v) : (bad w).card ≤ (W \ S).card := by
    apply card_le_card_of_injOn (fun x => x+w)
    · intro x hx
      obtain ⟨t,miss⟩ := mem_filter.mp hx
      apply mem_sdiff.mpr
      refine ⟨?_,miss⟩
      rcases hw with rfl | rfl | rfl
      · simpa using (inside _ t).1
      · exact (inside _ t).2.1
      · exact (inside _ t).2.2
    · exact (add_left_injective w).injOn
  have cov : T ⊆ (bad 0 ∪ bad u) ∪ bad v := by
    intro x hx
    by_contra miss
    have clean (w : ℤ × ℤ) (hw : w=0 ∨ w=u ∨ w=v) : x+w ∈ S := by
      by_contra h
      have mem : x ∈ bad w := mem_filter.mpr ⟨hx,h⟩
      rcases hw with rfl|rfl|rfl <;> simp [mem] at miss
    have h := avoids x (by simpa using clean 0 (by simp)) (x+u)
      (clean u (by simp)) (x+v) (clean v (by simp))
    simp only [Prod.fst_add,Prod.snd_add,add_sub_cancel_left,Prod.fst_sub,Prod.snd_sub] at h
    exact (not_lt_of_ge near) h
  have cap := card_le_card cov
  have uv := card_union_le (bad 0) (bad u)
  have all := card_union_le (bad 0 ∪ bad u) (bad v)
  have b0 := one 0 (by simp)
  have bu := one u (by simp)
  have bv := one v (by simp)
  change T.card ≤ 3*(W \ S).card
  omega
