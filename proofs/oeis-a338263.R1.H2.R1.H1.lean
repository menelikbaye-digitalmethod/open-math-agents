import OMAReductions.R_oeis_a338263_R1_H2_R1
import Mathlib


/-! Each `m ≤ 2000` is settled by an explicit witness; primality is checked by `norm_num`. -/

set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_oeis_a338263_R1_H2_R1.H1 := by
  intro m h0 hN
  interval_cases m
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 2, 0, 1, by norm_num, (show ∃ r, _ = r * r from ⟨4, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 1, 3, 4, by norm_num, (show ∃ r, _ = r * r from ⟨8, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 2, 0, 3, by norm_num, (show ∃ r, _ = r * r from ⟨6, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨2, 4, 0, 6, by norm_num, (show ∃ r, _ = r * r from ⟨12, by norm_num⟩), Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨2, by norm_num⟩))⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 4, 2, 1, by norm_num, (show ∃ r, _ = r * r from ⟨6, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 5, 8, 1, by norm_num, (show ∃ r, _ = r * r from ⟨9, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 0, 2, 5, by norm_num, (show ∃ r, _ = r * r from ⟨8, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨2, 0, 4, 10, by norm_num, (show ∃ r, _ = r * r from ⟨16, by norm_num⟩), Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨0, by norm_num⟩))⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 6, 1, 0, by norm_num, (show ∃ r, _ = r * r from ⟨5, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 1, 3, 12, by norm_num, (show ∃ r, _ = r * r from ⟨12, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 0, 3, 6, by norm_num, (show ∃ r, _ = r * r from ⟨9, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 1, 8, 11, by norm_num, (show ∃ r, _ = r * r from ⟨13, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 4, 6, 1, by norm_num, (show ∃ r, _ = r * r from ⟨8, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 5, 12, 7, by norm_num, (show ∃ r, _ = r * r from ⟨13, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨3, 6, 0, 3, by norm_num, (show ∃ r, _ = r * r from ⟨12, by norm_num⟩), Or.inr (Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨0, by norm_num⟩)))⟩
    · exact ⟨3, 3, 9, 12, by norm_num, (show ∃ r, _ = r * r from ⟨24, by norm_num⟩), Or.inr (Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨3, by norm_num⟩)))⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 4, 7, 2, by norm_num, (show ∃ r, _ = r * r from ⟨9, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨2, 8, 14, 4, by norm_num, (show ∃ r, _ = r * r from ⟨18, by norm_num⟩), Or.inr (Or.inr (Or.inr (show ∃ r, _ = r * r from ⟨2, by norm_num⟩)))⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨3, 5, 0, 6, by norm_num, (show ∃ r, _ = r * r from ⟨15, by norm_num⟩), Or.inr (Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨0, by norm_num⟩)))⟩
    · exact ⟨1, 0, 17, 5, by norm_num, (show ∃ r, _ = r * r from ⟨13, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 7, 0, 6, by norm_num, (show ∃ r, _ = r * r from ⟨9, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 9, 16, 3, by norm_num, (show ∃ r, _ = r * r from ⟨13, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 2, 5, 8, by norm_num, (show ∃ r, _ = r * r from ⟨11, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 1, 16, 11, by norm_num, (show ∃ r, _ = r * r from ⟨15, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 4, 7, 6, by norm_num, (show ∃ r, _ = r * r from ⟨11, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨2, 18, 4, 8, by norm_num, (show ∃ r, _ = r * r from ⟨18, by norm_num⟩), Or.inr (Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨2, by norm_num⟩)))⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 0, 3, 10, by norm_num, (show ∃ r, _ = r * r from ⟨11, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨2, 0, 6, 20, by norm_num, (show ∃ r, _ = r * r from ⟨22, by norm_num⟩), Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨0, by norm_num⟩))⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 6, 9, 0, by norm_num, (show ∃ r, _ = r * r from ⟨9, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 5, 20, 7, by norm_num, (show ∃ r, _ = r * r from ⟨15, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨7, 3, 2, 4, by norm_num, (show ∃ r, _ = r * r from ⟨21, by norm_num⟩), Or.inr (Or.inr (Or.inr (show ∃ r, _ = r * r from ⟨2, by norm_num⟩)))⟩
    · exact ⟨1, 1, 19, 12, by norm_num, (show ∃ r, _ = r * r from ⟨16, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 4, 6, 9, by norm_num, (show ∃ r, _ = r * r from ⟨12, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 15, 13, 12, by norm_num, (show ∃ r, _ = r * r from ⟨16, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 2, 4, 11, by norm_num, (show ∃ r, _ = r * r from ⟨12, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 23, 5, 4, by norm_num, (show ∃ r, _ = r * r from ⟨12, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 2, 12, 1, by norm_num, (show ∃ r, _ = r * r from ⟨10, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨2, 4, 24, 2, by norm_num, (show ∃ r, _ = r * r from ⟨20, by norm_num⟩), Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨2, by norm_num⟩))⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨3, 4, 5, 10, by norm_num, (show ∃ r, _ = r * r from ⟨21, by norm_num⟩), Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨2, by norm_num⟩))⟩
    · exact ⟨9, 5, 20, 7, by norm_num, (show ∃ r, _ = r * r from ⟨45, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨3, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨9, 2, 0, 1, by norm_num, (show ∃ r, _ = r * r from ⟨12, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨3, by norm_num⟩)⟩
    · exact ⟨1, 9, 24, 3, by norm_num, (show ∃ r, _ = r * r from ⟨15, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 0, 2, 13, by norm_num, (show ∃ r, _ = r * r from ⟨12, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨2, 0, 4, 26, by norm_num, (show ∃ r, _ = r * r from ⟨24, by norm_num⟩), Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨0, by norm_num⟩))⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨7, 0, 6, 7, by norm_num, (show ∃ r, _ = r * r from ⟨28, by norm_num⟩), Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨0, by norm_num⟩))⟩
    · exact ⟨5, 9, 24, 5, by norm_num, (show ∃ r, _ = r * r from ⟨35, by norm_num⟩), Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨3, by norm_num⟩))⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 8, 10, 5, by norm_num, (show ∃ r, _ = r * r from ⟨12, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨2, 16, 20, 10, by norm_num, (show ∃ r, _ = r * r from ⟨24, by norm_num⟩), Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨4, by norm_num⟩))⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 14, 1, 0, by norm_num, (show ∃ r, _ = r * r from ⟨7, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 13, 0, 25, by norm_num, (show ∃ r, _ = r * r from ⟨17, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 13, 6, 0, by norm_num, (show ∃ r, _ = r * r from ⟨9, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 9, 27, 4, by norm_num, (show ∃ r, _ = r * r from ⟨16, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨3, 0, 1, 14, by norm_num, (show ∃ r, _ = r * r from ⟨21, by norm_num⟩), Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨0, by norm_num⟩))⟩
    · exact ⟨1, 4, 29, 1, by norm_num, (show ∃ r, _ = r * r from ⟨15, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 13, 6, 4, by norm_num, (show ∃ r, _ = r * r from ⟨11, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 25, 3, 16, by norm_num, (show ∃ r, _ = r * r from ⟨16, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨9, 4, 7, 2, by norm_num, (show ∃ r, _ = r * r from ⟨27, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨3, by norm_num⟩)⟩
    · exact ⟨3, 4, 23, 19, by norm_num, (show ∃ r, _ = r * r from ⟨33, by norm_num⟩), Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨2, by norm_num⟩))⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨3, 3, 14, 4, by norm_num, (show ∃ r, _ = r * r from ⟨21, by norm_num⟩), Or.inr (Or.inr (Or.inr (show ∃ r, _ = r * r from ⟨2, by norm_num⟩)))⟩
    · exact ⟨5, 11, 1, 28, by norm_num, (show ∃ r, _ = r * r from ⟨40, by norm_num⟩), Or.inr (Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)))⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨7, 12, 1, 2, by norm_num, (show ∃ r, _ = r * r from ⟨21, by norm_num⟩), Or.inr (Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)))⟩
    · exact ⟨1, 23, 21, 4, by norm_num, (show ∃ r, _ = r * r from ⟨16, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 10, 12, 3, by norm_num, (show ∃ r, _ = r * r from ⟨12, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 9, 19, 24, by norm_num, (show ∃ r, _ = r * r from ⟨20, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨5, 14, 4, 1, by norm_num, (show ∃ r, _ = r * r from ⟨20, by norm_num⟩), Or.inr (Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨2, by norm_num⟩)))⟩
    · exact ⟨3, 3, 32, 1, by norm_num, (show ∃ r, _ = r * r from ⟨27, by norm_num⟩), Or.inr (Or.inr (Or.inr (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)))⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 8, 6, 13, by norm_num, (show ∃ r, _ = r * r from ⟨14, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨2, 16, 12, 26, by norm_num, (show ∃ r, _ = r * r from ⟨28, by norm_num⟩), Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨4, by norm_num⟩))⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 6, 4, 15, by norm_num, (show ∃ r, _ = r * r from ⟨14, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨6, 0, 12, 30, by norm_num, (show ∃ r, _ = r * r from ⟨48, by norm_num⟩), Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨0, by norm_num⟩))⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 10, 8, 11, by norm_num, (show ∃ r, _ = r * r from ⟨14, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 1, 11, 32, by norm_num, (show ∃ r, _ = r * r from ⟨20, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 15, 8, 2, by norm_num, (show ∃ r, _ = r * r from ⟨11, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 29, 16, 9, by norm_num, (show ∃ r, _ = r * r from ⟨17, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨3, 5, 16, 2, by norm_num, (show ∃ r, _ = r * r from ⟨21, by norm_num⟩), Or.inr (Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨4, by norm_num⟩)))⟩
    · exact ⟨6, 10, 32, 4, by norm_num, (show ∃ r, _ = r * r from ⟨42, by norm_num⟩), Or.inr (Or.inr (Or.inr (show ∃ r, _ = r * r from ⟨2, by norm_num⟩)))⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 4, 2, 17, by norm_num, (show ∃ r, _ = r * r from ⟨14, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨2, 8, 4, 34, by norm_num, (show ∃ r, _ = r * r from ⟨28, by norm_num⟩), Or.inr (Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨2, by norm_num⟩)))⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨7, 0, 5, 14, by norm_num, (show ∃ r, _ = r * r from ⟨35, by norm_num⟩), Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨0, by norm_num⟩))⟩
    · exact ⟨1, 15, 5, 32, by norm_num, (show ∃ r, _ = r * r from ⟨20, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 12, 10, 9, by norm_num, (show ∃ r, _ = r * r from ⟨14, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 1, 24, 27, by norm_num, (show ∃ r, _ = r * r from ⟨21, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨9, 0, 2, 13, by norm_num, (show ∃ r, _ = r * r from ⟨36, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨3, by norm_num⟩)⟩
    · exact ⟨1, 5, 28, 23, by norm_num, (show ∃ r, _ = r * r from ⟨21, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 1, 18, 4, by norm_num, (show ∃ r, _ = r * r from ⟨13, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 37, 0, 1, by norm_num, (show ∃ r, _ = r * r from ⟨11, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨3, 18, 3, 0, by norm_num, (show ∃ r, _ = r * r from ⟨15, by norm_num⟩), Or.inr (Or.inr (Or.inr (show ∃ r, _ = r * r from ⟨0, by norm_num⟩)))⟩
    · exact ⟨3, 3, 9, 36, by norm_num, (show ∃ r, _ = r * r from ⟨36, by norm_num⟩), Or.inr (Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨3, by norm_num⟩)))⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨9, 14, 1, 0, by norm_num, (show ∃ r, _ = r * r from ⟨21, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨3, by norm_num⟩)⟩
    · exact ⟨5, 24, 9, 27, by norm_num, (show ∃ r, _ = r * r from ⟨45, by norm_num⟩), Or.inr (Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨3, by norm_num⟩)))⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 2, 0, 19, by norm_num, (show ∃ r, _ = r * r from ⟨14, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 4, 37, 9, by norm_num, (show ∃ r, _ = r * r from ⟨19, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 0, 18, 7, by norm_num, (show ∃ r, _ = r * r from ⟨14, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨2, 0, 36, 14, by norm_num, (show ∃ r, _ = r * r from ⟨28, by norm_num⟩), Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨0, by norm_num⟩))⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 10, 5, 16, by norm_num, (show ∃ r, _ = r * r from ⟨15, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 0, 33, 21, by norm_num, (show ∃ r, _ = r * r from ⟨21, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 12, 7, 14, by norm_num, (show ∃ r, _ = r * r from ⟨15, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 7, 37, 12, by norm_num, (show ∃ r, _ = r * r from ⟨20, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 8, 3, 18, by norm_num, (show ∃ r, _ = r * r from ⟨15, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨2, 16, 6, 36, by norm_num, (show ∃ r, _ = r * r from ⟨30, by norm_num⟩), Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨4, by norm_num⟩))⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 18, 0, 9, by norm_num, (show ∃ r, _ = r * r from ⟨12, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨2, 36, 0, 18, by norm_num, (show ∃ r, _ = r * r from ⟨24, by norm_num⟩), Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨6, by norm_num⟩))⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 3, 20, 2, by norm_num, (show ∃ r, _ = r * r from ⟨13, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 31, 21, 16, by norm_num, (show ∃ r, _ = r * r from ⟨20, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 14, 9, 12, by norm_num, (show ∃ r, _ = r * r from ⟨15, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 13, 36, 15, by norm_num, (show ∃ r, _ = r * r from ⟨21, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 2, 20, 5, by norm_num, (show ∃ r, _ = r * r from ⟨14, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨2, 4, 40, 10, by norm_num, (show ∃ r, _ = r * r from ⟨28, by norm_num⟩), Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨2, by norm_num⟩))⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 6, 1, 20, by norm_num, (show ∃ r, _ = r * r from ⟨15, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨5, 40, 5, 9, by norm_num, (show ∃ r, _ = r * r from ⟨35, by norm_num⟩), Or.inr (Or.inr (Or.inr (show ∃ r, _ = r * r from ⟨3, by norm_num⟩)))⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨3, 16, 2, 13, by norm_num, (show ∃ r, _ = r * r from ⟨24, by norm_num⟩), Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨4, by norm_num⟩))⟩
    · exact ⟨3, 11, 32, 25, by norm_num, (show ∃ r, _ = r * r from ⟨39, by norm_num⟩), Or.inr (Or.inr (Or.inr (show ∃ r, _ = r * r from ⟨5, by norm_num⟩)))⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 10, 8, 17, by norm_num, (show ∃ r, _ = r * r from ⟨16, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨2, 20, 16, 34, by norm_num, (show ∃ r, _ = r * r from ⟨32, by norm_num⟩), Or.inr (Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨4, by norm_num⟩)))⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 8, 6, 19, by norm_num, (show ∃ r, _ = r * r from ⟨16, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨2, 16, 12, 38, by norm_num, (show ∃ r, _ = r * r from ⟨32, by norm_num⟩), Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨4, by norm_num⟩))⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 12, 10, 15, by norm_num, (show ∃ r, _ = r * r from ⟨16, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 33, 3, 28, by norm_num, (show ∃ r, _ = r * r from ⟨20, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 16, 11, 10, by norm_num, (show ∃ r, _ = r * r from ⟨15, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 8, 41, 13, by norm_num, (show ∃ r, _ = r * r from ⟨21, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 20, 7, 6, by norm_num, (show ∃ r, _ = r * r from ⟨13, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 16, 13, 39, by norm_num, (show ∃ r, _ = r * r from ⟨23, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 0, 18, 13, by norm_num, (show ∃ r, _ = r * r from ⟨16, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 24, 21, 31, by norm_num, (show ∃ r, _ = r * r from ⟨23, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨7, 4, 10, 17, by norm_num, (show ∃ r, _ = r * r from ⟨42, by norm_num⟩), Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨2, by norm_num⟩))⟩
    · exact ⟨1, 17, 40, 11, by norm_num, (show ∃ r, _ = r * r from ⟨21, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 4, 22, 3, by norm_num, (show ∃ r, _ = r * r from ⟨14, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 41, 19, 0, by norm_num, (show ∃ r, _ = r * r from ⟨16, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨3, 1, 20, 10, by norm_num, (show ∃ r, _ = r * r from ⟨27, by norm_num⟩), Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩))⟩
    · exact ⟨1, 12, 9, 43, by norm_num, (show ∃ r, _ = r * r from ⟨23, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 2, 20, 11, by norm_num, (show ∃ r, _ = r * r from ⟨16, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 1, 44, 13, by norm_num, (show ∃ r, _ = r * r from ⟨21, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨3, 20, 6, 9, by norm_num, (show ∃ r, _ = r * r from ⟨24, by norm_num⟩), Or.inr (Or.inr (Or.inr (show ∃ r, _ = r * r from ⟨3, by norm_num⟩)))⟩
    · exact ⟨1, 25, 12, 37, by norm_num, (show ∃ r, _ = r * r from ⟨23, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨9, 10, 5, 16, by norm_num, (show ∃ r, _ = r * r from ⟨45, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨3, by norm_num⟩)⟩
    · exact ⟨1, 12, 45, 1, by norm_num, (show ∃ r, _ = r * r from ⟨19, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 4, 2, 23, by norm_num, (show ∃ r, _ = r * r from ⟨16, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 41, 11, 20, by norm_num, (show ∃ r, _ = r * r from ⟨20, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 18, 13, 8, by norm_num, (show ∃ r, _ = r * r from ⟨15, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨2, 36, 26, 16, by norm_num, (show ∃ r, _ = r * r from ⟨30, by norm_num⟩), Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨6, by norm_num⟩))⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨9, 18, 0, 9, by norm_num, (show ∃ r, _ = r * r from ⟨36, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨3, by norm_num⟩)⟩
    · exact ⟨1, 15, 45, 4, by norm_num, (show ∃ r, _ = r * r from ⟨20, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 16, 14, 11, by norm_num, (show ∃ r, _ = r * r from ⟨16, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 1, 19, 44, by norm_num, (show ∃ r, _ = r * r from ⟨24, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 1, 18, 16, by norm_num, (show ∃ r, _ = r * r from ⟨17, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 5, 48, 1, by norm_num, (show ∃ r, _ = r * r from ⟨19, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 18, 16, 3, by norm_num, (show ∃ r, _ = r * r from ⟨14, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨2, 36, 32, 6, by norm_num, (show ∃ r, _ = r * r from ⟨28, by norm_num⟩), Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨6, by norm_num⟩))⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨3, 6, 16, 17, by norm_num, (show ∃ r, _ = r * r from ⟨30, by norm_num⟩), Or.inr (Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨4, by norm_num⟩)))⟩
    · exact ⟨1, 32, 29, 23, by norm_num, (show ∃ r, _ = r * r from ⟨23, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 3, 20, 14, by norm_num, (show ∃ r, _ = r * r from ⟨17, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 21, 44, 7, by norm_num, (show ∃ r, _ = r * r from ⟨21, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 6, 24, 1, by norm_num, (show ∃ r, _ = r * r from ⟨14, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 37, 0, 33, by norm_num, (show ∃ r, _ = r * r from ⟨21, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 21, 6, 12, by norm_num, (show ∃ r, _ = r * r from ⟨15, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 28, 5, 41, by norm_num, (show ∃ r, _ = r * r from ⟨23, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 2, 0, 25, by norm_num, (show ∃ r, _ = r * r from ⟨16, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 8, 33, 37, by norm_num, (show ∃ r, _ = r * r from ⟨25, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨9, 16, 11, 10, by norm_num, (show ∃ r, _ = r * r from ⟨45, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨3, by norm_num⟩)⟩
    · exact ⟨1, 36, 13, 33, by norm_num, (show ∃ r, _ = r * r from ⟨23, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨3, 0, 10, 23, by norm_num, (show ∃ r, _ = r * r from ⟨30, by norm_num⟩), Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨0, by norm_num⟩))⟩
    · exact ⟨1, 31, 29, 28, by norm_num, (show ∃ r, _ = r * r from ⟨24, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 5, 22, 12, by norm_num, (show ∃ r, _ = r * r from ⟨17, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 1, 51, 4, by norm_num, (show ∃ r, _ = r * r from ⟨20, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 6, 24, 7, by norm_num, (show ∃ r, _ = r * r from ⟨16, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 0, 25, 45, by norm_num, (show ∃ r, _ = r * r from ⟨25, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨9, 4, 22, 3, by norm_num, (show ∃ r, _ = r * r from ⟨42, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨3, by norm_num⟩)⟩
    · exact ⟨1, 16, 49, 5, by norm_num, (show ∃ r, _ = r * r from ⟨21, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨13, 2, 16, 9, by norm_num, (show ∃ r, _ = r * r from ⟨52, by norm_num⟩), Or.inr (Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨4, by norm_num⟩)))⟩
    · exact ⟨1, 5, 40, 33, by norm_num, (show ∃ r, _ = r * r from ⟨25, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 10, 12, 21, by norm_num, (show ∃ r, _ = r * r from ⟨18, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 36, 33, 19, by norm_num, (show ∃ r, _ = r * r from ⟨23, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 1, 26, 4, by norm_num, (show ∃ r, _ = r * r from ⟨15, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 7, 5, 52, by norm_num, (show ∃ r, _ = r * r from ⟨24, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 12, 14, 19, by norm_num, (show ∃ r, _ = r * r from ⟨18, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 9, 52, 5, by norm_num, (show ∃ r, _ = r * r from ⟨21, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨9, 4, 2, 23, by norm_num, (show ∃ r, _ = r * r from ⟨48, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨3, by norm_num⟩)⟩
    · exact ⟨3, 0, 51, 15, by norm_num, (show ∃ r, _ = r * r from ⟨39, by norm_num⟩), Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨0, by norm_num⟩))⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨7, 16, 2, 19, by norm_num, (show ∃ r, _ = r * r from ⟨42, by norm_num⟩), Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨4, by norm_num⟩))⟩
    · exact ⟨1, 25, 43, 20, by norm_num, (show ∃ r, _ = r * r from ⟨24, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 6, 8, 25, by norm_num, (show ∃ r, _ = r * r from ⟨18, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 37, 4, 39, by norm_num, (show ∃ r, _ = r * r from ⟨23, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨7, 14, 0, 21, by norm_num, (show ∃ r, _ = r * r from ⟨42, by norm_num⟩), Or.inr (Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨0, by norm_num⟩)))⟩
    · exact ⟨1, 25, 3, 48, by norm_num, (show ∃ r, _ = r * r from ⟨24, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 14, 16, 17, by norm_num, (show ∃ r, _ = r * r from ⟨18, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 41, 8, 35, by norm_num, (show ∃ r, _ = r * r from ⟨23, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 16, 3, 22, by norm_num, (show ∃ r, _ = r * r from ⟨17, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 44, 21, 25, by norm_num, (show ∃ r, _ = r * r from ⟨23, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨3, 7, 26, 4, by norm_num, (show ∃ r, _ = r * r from ⟨27, by norm_num⟩), Or.inr (Or.inr (Or.inr (show ∃ r, _ = r * r from ⟨2, by norm_num⟩)))⟩
    · exact ⟨5, 41, 36, 3, by norm_num, (show ∃ r, _ = r * r from ⟨45, by norm_num⟩), Or.inr (Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨6, by norm_num⟩)))⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 8, 26, 5, by norm_num, (show ∃ r, _ = r * r from ⟨16, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 41, 19, 32, by norm_num, (show ∃ r, _ = r * r from ⟨24, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 0, 22, 17, by norm_num, (show ∃ r, _ = r * r from ⟨18, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 13, 48, 25, by norm_num, (show ∃ r, _ = r * r from ⟨25, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 4, 6, 27, by norm_num, (show ∃ r, _ = r * r from ⟨18, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 45, 12, 31, by norm_num, (show ∃ r, _ = r * r from ⟨23, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 22, 17, 4, by norm_num, (show ∃ r, _ = r * r from ⟨15, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 56, 1, 5, by norm_num, (show ∃ r, _ = r * r from ⟨15, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 3, 28, 2, by norm_num, (show ∃ r, _ = r * r from ⟨15, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 40, 37, 15, by norm_num, (show ∃ r, _ = r * r from ⟨23, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 2, 24, 15, by norm_num, (show ∃ r, _ = r * r from ⟨18, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨2, 4, 48, 30, by norm_num, (show ∃ r, _ = r * r from ⟨36, by norm_num⟩), Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨2, by norm_num⟩))⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨9, 5, 22, 12, by norm_num, (show ∃ r, _ = r * r from ⟨51, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨3, by norm_num⟩)⟩
    · exact ⟨9, 13, 48, 25, by norm_num, (show ∃ r, _ = r * r from ⟨75, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨3, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 9, 26, 8, by norm_num, (show ∃ r, _ = r * r from ⟨17, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 15, 53, 16, by norm_num, (show ∃ r, _ = r * r from ⟨24, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 0, 27, 10, by norm_num, (show ∃ r, _ = r * r from ⟨17, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨2, 0, 54, 20, by norm_num, (show ∃ r, _ = r * r from ⟨34, by norm_num⟩), Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨0, by norm_num⟩))⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨5, 17, 22, 4, by norm_num, (show ∃ r, _ = r * r from ⟨35, by norm_num⟩), Or.inr (Or.inr (Or.inr (show ∃ r, _ = r * r from ⟨2, by norm_num⟩)))⟩
    · exact ⟨1, 52, 5, 25, by norm_num, (show ∃ r, _ = r * r from ⟨21, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 10, 13, 24, by norm_num, (show ∃ r, _ = r * r from ⟨19, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 12, 29, 49, by norm_num, (show ∃ r, _ = r * r from ⟨27, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 12, 15, 22, by norm_num, (show ∃ r, _ = r * r from ⟨19, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 0, 57, 13, by norm_num, (show ∃ r, _ = r * r from ⟨23, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 2, 4, 29, by norm_num, (show ∃ r, _ = r * r from ⟨18, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 5, 32, 49, by norm_num, (show ∃ r, _ = r * r from ⟨27, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 24, 2, 17, by norm_num, (show ∃ r, _ = r * r from ⟨16, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨2, 48, 4, 34, by norm_num, (show ∃ r, _ = r * r from ⟨32, by norm_num⟩), Or.inr (Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨2, by norm_num⟩)))⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨3, 4, 13, 26, by norm_num, (show ∃ r, _ = r * r from ⟨33, by norm_num⟩), Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨2, by norm_num⟩))⟩
    · exact ⟨9, 52, 5, 25, by norm_num, (show ∃ r, _ = r * r from ⟨63, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨3, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 14, 17, 20, by norm_num, (show ∃ r, _ = r * r from ⟨19, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 4, 41, 43, by norm_num, (show ∃ r, _ = r * r from ⟨27, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 10, 28, 3, by norm_num, (show ∃ r, _ = r * r from ⟨16, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 0, 37, 47, by norm_num, (show ∃ r, _ = r * r from ⟨27, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 6, 9, 28, by norm_num, (show ∃ r, _ = r * r from ⟨19, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 8, 45, 39, by norm_num, (show ∃ r, _ = r * r from ⟨27, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 2, 29, 8, by norm_num, (show ∃ r, _ = r * r from ⟨17, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨2, 4, 58, 16, by norm_num, (show ∃ r, _ = r * r from ⟨34, by norm_num⟩), Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨2, by norm_num⟩))⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 26, 4, 15, by norm_num, (show ∃ r, _ = r * r from ⟨16, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 57, 20, 5, by norm_num, (show ∃ r, _ = r * r from ⟨19, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 5, 30, 0, by norm_num, (show ∃ r, _ = r * r from ⟨15, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 4, 21, 57, by norm_num, (show ∃ r, _ = r * r from ⟨27, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨9, 0, 22, 17, by norm_num, (show ∃ r, _ = r * r from ⟨54, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨3, by norm_num⟩)⟩
    · exact ⟨1, 1, 59, 16, by norm_num, (show ∃ r, _ = r * r from ⟨24, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 6, 28, 11, by norm_num, (show ∃ r, _ = r * r from ⟨18, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 12, 49, 35, by norm_num, (show ∃ r, _ = r * r from ⟨27, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨9, 22, 17, 4, by norm_num, (show ∃ r, _ = r * r from ⟨45, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨3, by norm_num⟩)⟩
    · exact ⟨18, 50, 20, 16, by norm_num, (show ∃ r, _ = r * r from ⟨90, by norm_num⟩), Or.inr (Or.inr (Or.inr (show ∃ r, _ = r * r from ⟨4, by norm_num⟩)))⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨9, 3, 28, 2, by norm_num, (show ∃ r, _ = r * r from ⟨45, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨3, by norm_num⟩)⟩
    · exact ⟨1, 21, 48, 33, by norm_num, (show ∃ r, _ = r * r from ⟨27, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 0, 2, 31, by norm_num, (show ∃ r, _ = r * r from ⟨18, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 21, 56, 17, by norm_num, (show ∃ r, _ = r * r from ⟨25, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨5, 30, 5, 0, by norm_num, (show ∃ r, _ = r * r from ⟨25, by norm_num⟩), Or.inr (Or.inr (Or.inr (show ∃ r, _ = r * r from ⟨0, by norm_num⟩)))⟩
    · exact ⟨1, 15, 37, 48, by norm_num, (show ∃ r, _ = r * r from ⟨28, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨5, 26, 1, 16, by norm_num, (show ∃ r, _ = r * r from ⟨35, by norm_num⟩), Or.inr (Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)))⟩
    · exact ⟨9, 12, 49, 35, by norm_num, (show ∃ r, _ = r * r from ⟨81, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨3, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 13, 6, 28, by norm_num, (show ∃ r, _ = r * r from ⟨19, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 61, 4, 15, by norm_num, (show ∃ r, _ = r * r from ⟨19, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨3, 0, 9, 30, by norm_num, (show ∃ r, _ = r * r from ⟨33, by norm_num⟩), Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨0, by norm_num⟩))⟩
    · exact ⟨1, 48, 13, 39, by norm_num, (show ∃ r, _ = r * r from ⟨25, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 20, 22, 11, by norm_num, (show ∃ r, _ = r * r from ⟨18, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 7, 29, 56, by norm_num, (show ∃ r, _ = r * r from ⟨28, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 4, 31, 6, by norm_num, (show ∃ r, _ = r * r from ⟨17, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 25, 27, 52, by norm_num, (show ∃ r, _ = r * r from ⟨28, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 6, 16, 27, by norm_num, (show ∃ r, _ = r * r from ⟨20, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨2, 36, 42, 32, by norm_num, (show ∃ r, _ = r * r from ⟨38, by norm_num⟩), Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨6, by norm_num⟩))⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 10, 20, 23, by norm_num, (show ∃ r, _ = r * r from ⟨20, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨2, 40, 4, 50, by norm_num, (show ∃ r, _ = r * r from ⟨36, by norm_num⟩), Or.inr (Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨2, by norm_num⟩)))⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 11, 4, 30, by norm_num, (show ∃ r, _ = r * r from ⟨19, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 1, 43, 48, by norm_num, (show ∃ r, _ = r * r from ⟨28, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 8, 30, 9, by norm_num, (show ∃ r, _ = r * r from ⟨18, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 57, 24, 19, by norm_num, (show ∃ r, _ = r * r from ⟨23, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 2, 5, 32, by norm_num, (show ∃ r, _ = r * r from ⟨19, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 52, 17, 35, by norm_num, (show ∃ r, _ = r * r from ⟨25, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨5, 16, 26, 9, by norm_num, (show ∃ r, _ = r * r from ⟨40, by norm_num⟩), Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨4, by norm_num⟩))⟩
    · exact ⟨1, 17, 19, 60, by norm_num, (show ∃ r, _ = r * r from ⟨28, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 12, 22, 21, by norm_num, (show ∃ r, _ = r * r from ⟨20, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 9, 51, 40, by norm_num, (show ∃ r, _ = r * r from ⟨28, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨3, 9, 28, 14, by norm_num, (show ∃ r, _ = r * r from ⟨33, by norm_num⟩), Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨3, by norm_num⟩))⟩
    · exact ⟨1, 8, 65, 5, by norm_num, (show ∃ r, _ = r * r from ⟨23, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 13, 30, 4, by norm_num, (show ∃ r, _ = r * r from ⟨17, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨2, 60, 16, 22, by norm_num, (show ∃ r, _ = r * r from ⟨32, by norm_num⟩), Or.inr (Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨4, by norm_num⟩)))⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨3, 16, 25, 14, by norm_num, (show ∃ r, _ = r * r from ⟨33, by norm_num⟩), Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨4, by norm_num⟩))⟩
    · exact ⟨1, 20, 57, 27, by norm_num, (show ∃ r, _ = r * r from ⟨27, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 26, 8, 19, by norm_num, (show ∃ r, _ = r * r from ⟨18, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 64, 17, 5, by norm_num, (show ∃ r, _ = r * r from ⟨19, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 2, 12, 31, by norm_num, (show ∃ r, _ = r * r from ⟨20, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 32, 57, 13, by norm_num, (show ∃ r, _ = r * r from ⟨25, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 26, 21, 0, by norm_num, (show ∃ r, _ = r * r from ⟨15, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨2, 52, 42, 0, by norm_num, (show ∃ r, _ = r * r from ⟨30, by norm_num⟩), Or.inr (Or.inr (Or.inr (show ∃ r, _ = r * r from ⟨0, by norm_num⟩)))⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 20, 23, 14, by norm_num, (show ∃ r, _ = r * r from ⟨19, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨6, 66, 8, 4, by norm_num, (show ∃ r, _ = r * r from ⟨42, by norm_num⟩), Or.inr (Or.inr (Or.inr (show ∃ r, _ = r * r from ⟨2, by norm_num⟩)))⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 14, 24, 19, by norm_num, (show ∃ r, _ = r * r from ⟨20, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 56, 21, 31, by norm_num, (show ∃ r, _ = r * r from ⟨25, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 6, 33, 4, by norm_num, (show ∃ r, _ = r * r from ⟨17, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 12, 45, 49, by norm_num, (show ∃ r, _ = r * r from ⟨29, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨5, 26, 16, 13, by norm_num, (show ∃ r, _ = r * r from ⟨40, by norm_num⟩), Or.inr (Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨4, by norm_num⟩)))⟩
    · exact ⟨1, 29, 56, 25, by norm_num, (show ∃ r, _ = r * r from ⟨27, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨5, 2, 32, 9, by norm_num, (show ∃ r, _ = r * r from ⟨40, by norm_num⟩), Or.inr (Or.inr (Or.inr (show ∃ r, _ = r * r from ⟨3, by norm_num⟩)))⟩
    · exact ⟨1, 4, 37, 57, by norm_num, (show ∃ r, _ = r * r from ⟨29, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 0, 3, 34, by norm_num, (show ∃ r, _ = r * r from ⟨19, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 39, 21, 52, by norm_num, (show ∃ r, _ = r * r from ⟨28, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 10, 32, 7, by norm_num, (show ∃ r, _ = r * r from ⟨18, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 60, 33, 3, by norm_num, (show ∃ r, _ = r * r from ⟨21, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨9, 6, 16, 27, by norm_num, (show ∃ r, _ = r * r from ⟨60, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨3, by norm_num⟩)⟩
    · exact ⟨1, 5, 48, 49, by norm_num, (show ∃ r, _ = r * r from ⟨29, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 0, 10, 33, by norm_num, (show ∃ r, _ = r * r from ⟨20, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 57, 12, 37, by norm_num, (show ∃ r, _ = r * r from ⟨25, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨9, 11, 4, 30, by norm_num, (show ∃ r, _ = r * r from ⟨57, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨3, by norm_num⟩)⟩
    · exact ⟨1, 17, 59, 32, by norm_num, (show ∃ r, _ = r * r from ⟨28, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 7, 0, 34, by norm_num, (show ∃ r, _ = r * r from ⟨19, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 9, 11, 68, by norm_num, (show ∃ r, _ = r * r from ⟨28, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨3, 4, 34, 5, by norm_num, (show ∃ r, _ = r * r from ⟨30, by norm_num⟩), Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨2, by norm_num⟩))⟩
    · exact ⟨3, 45, 39, 36, by norm_num, (show ∃ r, _ = r * r from ⟨48, by norm_num⟩), Or.inr (Or.inr (Or.inr (show ∃ r, _ = r * r from ⟨6, by norm_num⟩)))⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 16, 26, 17, by norm_num, (show ∃ r, _ = r * r from ⟨20, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 20, 53, 41, by norm_num, (show ∃ r, _ = r * r from ⟨29, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 18, 8, 29, by norm_num, (show ∃ r, _ = r * r from ⟨20, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨2, 36, 16, 58, by norm_num, (show ∃ r, _ = r * r from ⟨40, by norm_num⟩), Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨6, by norm_num⟩))⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨3, 14, 20, 25, by norm_num, (show ∃ r, _ = r * r from ⟨36, by norm_num⟩), Or.inr (Or.inr (Or.inr (show ∃ r, _ = r * r from ⟨5, by norm_num⟩)))⟩
    · exact ⟨1, 60, 25, 27, by norm_num, (show ∃ r, _ = r * r from ⟨25, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨5, 34, 4, 5, by norm_num, (show ∃ r, _ = r * r from ⟨30, by norm_num⟩), Or.inr (Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨2, by norm_num⟩)))⟩
    · exact ⟨1, 13, 56, 41, by norm_num, (show ∃ r, _ = r * r from ⟨29, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 15, 32, 2, by norm_num, (show ∃ r, _ = r * r from ⟨17, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 0, 53, 47, by norm_num, (show ∃ r, _ = r * r from ⟨29, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 0, 30, 19, by norm_num, (show ∃ r, _ = r * r from ⟨20, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 60, 37, 9, by norm_num, (show ∃ r, _ = r * r from ⟨23, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 12, 15, 30, by norm_num, (show ∃ r, _ = r * r from ⟨21, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨18, 4, 24, 62, by norm_num, (show ∃ r, _ = r * r from ⟨120, by norm_num⟩), Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨2, by norm_num⟩))⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨3, 35, 6, 0, by norm_num, (show ∃ r, _ = r * r from ⟨21, by norm_num⟩), Or.inr (Or.inr (Or.inr (show ∃ r, _ = r * r from ⟨0, by norm_num⟩)))⟩
    · exact ⟨1, 4, 57, 43, by norm_num, (show ∃ r, _ = r * r from ⟨29, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨3, 16, 22, 23, by norm_num, (show ∃ r, _ = r * r from ⟨36, by norm_num⟩), Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨4, by norm_num⟩))⟩
    · exact ⟨1, 68, 21, 9, by norm_num, (show ∃ r, _ = r * r from ⟨21, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 8, 35, 2, by norm_num, (show ∃ r, _ = r * r from ⟨17, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 23, 5, 68, by norm_num, (show ∃ r, _ = r * r from ⟨28, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 1, 34, 12, by norm_num, (show ∃ r, _ = r * r from ⟨19, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 5, 72, 1, by norm_num, (show ∃ r, _ = r * r from ⟨23, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨15, 29, 4, 2, by norm_num, (show ∃ r, _ = r * r from ⟨45, by norm_num⟩), Or.inr (Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨2, by norm_num⟩)))⟩
    · exact ⟨5, 48, 53, 9, by norm_num, (show ∃ r, _ = r * r from ⟨55, by norm_num⟩), Or.inr (Or.inr (Or.inr (show ∃ r, _ = r * r from ⟨3, by norm_num⟩)))⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 2, 32, 17, by norm_num, (show ∃ r, _ = r * r from ⟨20, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨2, 4, 64, 34, by norm_num, (show ∃ r, _ = r * r from ⟨40, by norm_num⟩), Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨2, by norm_num⟩))⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 12, 34, 5, by norm_num, (show ∃ r, _ = r * r from ⟨18, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 8, 61, 39, by norm_num, (show ∃ r, _ = r * r from ⟨29, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 18, 28, 15, by norm_num, (show ∃ r, _ = r * r from ⟨20, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨2, 36, 56, 30, by norm_num, (show ∃ r, _ = r * r from ⟨40, by norm_num⟩), Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨6, by norm_num⟩))⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 8, 11, 34, by norm_num, (show ∃ r, _ = r * r from ⟨21, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 28, 65, 19, by norm_num, (show ∃ r, _ = r * r from ⟨27, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 34, 12, 7, by norm_num, (show ∃ r, _ = r * r from ⟨16, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨10, 68, 18, 16, by norm_num, (show ∃ r, _ = r * r from ⟨70, by norm_num⟩), Or.inr (Or.inr (Or.inr (show ∃ r, _ = r * r from ⟨4, by norm_num⟩)))⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨3, 4, 10, 35, by norm_num, (show ∃ r, _ = r * r from ⟨36, by norm_num⟩), Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨2, by norm_num⟩))⟩
    · exact ⟨6, 36, 48, 42, by norm_num, (show ∃ r, _ = r * r from ⟨72, by norm_num⟩), Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨6, by norm_num⟩))⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨3, 36, 2, 7, by norm_num, (show ∃ r, _ = r * r from ⟨24, by norm_num⟩), Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨6, by norm_num⟩))⟩
    · exact ⟨1, 64, 29, 23, by norm_num, (show ∃ r, _ = r * r from ⟨25, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 12, 2, 35, by norm_num, (show ∃ r, _ = r * r from ⟨20, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 71, 21, 4, by norm_num, (show ∃ r, _ = r * r from ⟨20, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨5, 1, 6, 36, by norm_num, (show ∃ r, _ = r * r from ⟨45, by norm_num⟩), Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩))⟩
    · exact ⟨1, 65, 3, 36, by norm_num, (show ∃ r, _ = r * r from ⟨24, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 32, 14, 13, by norm_num, (show ∃ r, _ = r * r from ⟨18, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨2, 64, 28, 26, by norm_num, (show ∃ r, _ = r * r from ⟨36, by norm_num⟩), Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨8, by norm_num⟩))⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 4, 34, 15, by norm_num, (show ∃ r, _ = r * r from ⟨20, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 7, 69, 28, by norm_num, (show ∃ r, _ = r * r from ⟨28, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 3, 36, 10, by norm_num, (show ∃ r, _ = r * r from ⟨19, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 21, 64, 33, by norm_num, (show ∃ r, _ = r * r from ⟨29, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 6, 9, 36, by norm_num, (show ∃ r, _ = r * r from ⟨21, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 49, 11, 56, by norm_num, (show ∃ r, _ = r * r from ⟨28, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 21, 14, 28, by norm_num, (show ∃ r, _ = r * r from ⟨21, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 25, 67, 24, by norm_num, (show ∃ r, _ = r * r from ⟨28, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨5, 30, 20, 9, by norm_num, (show ∃ r, _ = r * r from ⟨40, by norm_num⟩), Or.inr (Or.inr (Or.inr (show ∃ r, _ = r * r from ⟨3, by norm_num⟩)))⟩
    · exact ⟨1, 31, 69, 0, by norm_num, (show ∃ r, _ = r * r from ⟨24, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨3, 36, 5, 10, by norm_num, (show ∃ r, _ = r * r from ⟨27, by norm_num⟩), Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨6, by norm_num⟩))⟩
    · exact ⟨1, 37, 64, 17, by norm_num, (show ∃ r, _ = r * r from ⟨27, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 15, 8, 34, by norm_num, (show ∃ r, _ = r * r from ⟨21, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 1, 3, 76, by norm_num, (show ∃ r, _ = r * r from ⟨28, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 38, 0, 3, by norm_num, (show ∃ r, _ = r * r from ⟨12, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 39, 61, 24, by norm_num, (show ∃ r, _ = r * r from ⟨28, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 23, 16, 26, by norm_num, (show ∃ r, _ = r * r from ⟨21, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 40, 65, 5, by norm_num, (show ∃ r, _ = r * r from ⟨25, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 10, 0, 37, by norm_num, (show ∃ r, _ = r * r from ⟨20, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 68, 13, 33, by norm_num, (show ∃ r, _ = r * r from ⟨25, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨3, 34, 4, 17, by norm_num, (show ∃ r, _ = r * r from ⟨30, by norm_num⟩), Or.inr (Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨2, by norm_num⟩)))⟩
    · exact ⟨1, 17, 75, 0, by norm_num, (show ∃ r, _ = r * r from ⟨24, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 26, 28, 5, by norm_num, (show ∃ r, _ = r * r from ⟨18, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 28, 41, 59, by norm_num, (show ∃ r, _ = r * r from ⟨31, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨9, 18, 28, 15, by norm_num, (show ∃ r, _ = r * r from ⟨60, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨3, by norm_num⟩)⟩
    · exact ⟨1, 16, 69, 31, by norm_num, (show ∃ r, _ = r * r from ⟨29, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 6, 36, 13, by norm_num, (show ∃ r, _ = r * r from ⟨20, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 32, 69, 15, by norm_num, (show ∃ r, _ = r * r from ⟨27, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 4, 7, 38, by norm_num, (show ∃ r, _ = r * r from ⟨21, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨3, 51, 32, 49, by norm_num, (show ∃ r, _ = r * r from ⟨51, by norm_num⟩), Or.inr (Or.inr (Or.inr (show ∃ r, _ = r * r from ⟨7, by norm_num⟩)))⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 36, 14, 5, by norm_num, (show ∃ r, _ = r * r from ⟨16, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 32, 45, 55, by norm_num, (show ∃ r, _ = r * r from ⟨31, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 25, 18, 24, by norm_num, (show ∃ r, _ = r * r from ⟨21, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 33, 36, 61, by norm_num, (show ∃ r, _ = r * r from ⟨31, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 4, 26, 29, by norm_num, (show ∃ r, _ = r * r from ⟨22, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 16, 29, 71, by norm_num, (show ∃ r, _ = r * r from ⟨31, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 2, 24, 31, by norm_num, (show ∃ r, _ = r * r from ⟨22, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 25, 28, 69, by norm_num, (show ∃ r, _ = r * r from ⟨31, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 6, 28, 27, by norm_num, (show ∃ r, _ = r * r from ⟨22, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨5, 77, 12, 9, by norm_num, (show ∃ r, _ = r * r from ⟨45, by norm_num⟩), Or.inr (Or.inr (Or.inr (show ∃ r, _ = r * r from ⟨3, by norm_num⟩)))⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 1, 34, 20, by norm_num, (show ∃ r, _ = r * r from ⟨21, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 73, 11, 28, by norm_num, (show ∃ r, _ = r * r from ⟨24, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 12, 14, 35, by norm_num, (show ∃ r, _ = r * r from ⟨22, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 49, 12, 61, by norm_num, (show ∃ r, _ = r * r from ⟨29, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 0, 22, 33, by norm_num, (show ∃ r, _ = r * r from ⟨22, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 36, 49, 51, by norm_num, (show ∃ r, _ = r * r from ⟨31, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 11, 4, 38, by norm_num, (show ∃ r, _ = r * r from ⟨21, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨2, 52, 58, 16, by norm_num, (show ∃ r, _ = r * r from ⟨38, by norm_num⟩), Or.inr (Or.inr (Or.inr (show ∃ r, _ = r * r from ⟨4, by norm_num⟩)))⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 8, 30, 25, by norm_num, (show ∃ r, _ = r * r from ⟨22, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 36, 29, 65, by norm_num, (show ∃ r, _ = r * r from ⟨31, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨27, 4, 5, 10, by norm_num, (show ∃ r, _ = r * r from ⟨63, by norm_num⟩), Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨2, by norm_num⟩))⟩
    · exact ⟨1, 12, 25, 75, by norm_num, (show ∃ r, _ = r * r from ⟨31, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 40, 2, 1, by norm_num, (show ∃ r, _ = r * r from ⟨12, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 41, 44, 53, by norm_num, (show ∃ r, _ = r * r from ⟨31, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 10, 12, 37, by norm_num, (show ∃ r, _ = r * r from ⟨22, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 20, 73, 27, by norm_num, (show ∃ r, _ = r * r from ⟨29, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨3, 28, 14, 25, by norm_num, (show ∃ r, _ = r * r from ⟨36, by norm_num⟩), Or.inr (Or.inr (Or.inr (show ∃ r, _ = r * r from ⟨5, by norm_num⟩)))⟩
    · exact ⟨3, 23, 4, 77, by norm_num, (show ∃ r, _ = r * r from ⟨51, by norm_num⟩), Or.inr (Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨2, by norm_num⟩)))⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 2, 5, 40, by norm_num, (show ∃ r, _ = r * r from ⟨21, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨2, 4, 10, 80, by norm_num, (show ∃ r, _ = r * r from ⟨42, by norm_num⟩), Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨2, by norm_num⟩))⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 31, 24, 10, by norm_num, (show ∃ r, _ = r * r from ⟨19, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 15, 77, 20, by norm_num, (show ∃ r, _ = r * r from ⟨28, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨3, 16, 2, 37, by norm_num, (show ∃ r, _ = r * r from ⟨36, by norm_num⟩), Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨4, by norm_num⟩))⟩
    · exact ⟨6, 22, 44, 64, by norm_num, (show ∃ r, _ = r * r from ⟨78, by norm_num⟩), Or.inr (Or.inr (Or.inr (show ∃ r, _ = r * r from ⟨8, by norm_num⟩)))⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 10, 32, 23, by norm_num, (show ∃ r, _ = r * r from ⟨22, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 17, 20, 77, by norm_num, (show ∃ r, _ = r * r from ⟨31, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨9, 6, 36, 13, by norm_num, (show ∃ r, _ = r * r from ⟨60, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨3, by norm_num⟩)⟩
    · exact ⟨1, 23, 45, 64, by norm_num, (show ∃ r, _ = r * r from ⟨32, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨5, 36, 6, 17, by norm_num, (show ∃ r, _ = r * r from ⟨40, by norm_num⟩), Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨6, by norm_num⟩))⟩
    · exact ⟨1, 36, 69, 25, by norm_num, (show ∃ r, _ = r * r from ⟨29, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨5, 38, 13, 4, by norm_num, (show ∃ r, _ = r * r from ⟨35, by norm_num⟩), Or.inr (Or.inr (Or.inr (show ∃ r, _ = r * r from ⟨2, by norm_num⟩)))⟩
    · exact ⟨9, 15, 77, 20, by norm_num, (show ∃ r, _ = r * r from ⟨84, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨3, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 7, 40, 6, by norm_num, (show ∃ r, _ = r * r from ⟨19, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 8, 21, 79, by norm_num, (show ∃ r, _ = r * r from ⟨31, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 28, 30, 3, by norm_num, (show ∃ r, _ = r * r from ⟨18, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 9, 51, 64, by norm_num, (show ∃ r, _ = r * r from ⟨32, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 16, 38, 1, by norm_num, (show ∃ r, _ = r * r from ⟨18, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 37, 20, 71, by norm_num, (show ∃ r, _ = r * r from ⟨31, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 38, 16, 3, by norm_num, (show ∃ r, _ = r * r from ⟨16, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 76, 21, 25, by norm_num, (show ∃ r, _ = r * r from ⟨25, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨3, 16, 17, 34, by norm_num, (show ∃ r, _ = r * r from ⟨39, by norm_num⟩), Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨4, by norm_num⟩))⟩
    · exact ⟨5, 11, 81, 12, by norm_num, (show ∃ r, _ = r * r from ⟨60, by norm_num⟩), Or.inr (Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨9, by norm_num⟩)))⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 5, 38, 16, by norm_num, (show ∃ r, _ = r * r from ⟨21, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 17, 59, 56, by norm_num, (show ∃ r, _ = r * r from ⟨32, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 32, 22, 15, by norm_num, (show ∃ r, _ = r * r from ⟨20, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 33, 35, 68, by norm_num, (show ∃ r, _ = r * r from ⟨32, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 12, 34, 21, by norm_num, (show ∃ r, _ = r * r from ⟨22, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 33, 16, 75, by norm_num, (show ∃ r, _ = r * r from ⟨31, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨5, 10, 40, 1, by norm_num, (show ∃ r, _ = r * r from ⟨40, by norm_num⟩), Or.inr (Or.inr (Or.inr (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)))⟩
    · exact ⟨9, 76, 21, 25, by norm_num, (show ∃ r, _ = r * r from ⟨75, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨3, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨7, 2, 36, 19, by norm_num, (show ∃ r, _ = r * r from ⟨56, by norm_num⟩), Or.inr (Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨6, by norm_num⟩)))⟩
    · exact ⟨1, 1, 43, 72, by norm_num, (show ∃ r, _ = r * r from ⟨32, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨9, 40, 2, 1, by norm_num, (show ∃ r, _ = r * r from ⟨36, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨3, by norm_num⟩)⟩
    · exact ⟨1, 48, 1, 69, by norm_num, (show ∃ r, _ = r * r from ⟨29, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 0, 3, 42, by norm_num, (show ∃ r, _ = r * r from ⟨21, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 73, 20, 37, by norm_num, (show ∃ r, _ = r * r from ⟨27, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 6, 8, 41, by norm_num, (show ∃ r, _ = r * r from ⟨22, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 20, 13, 81, by norm_num, (show ∃ r, _ = r * r from ⟨31, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨3, 42, 3, 0, by norm_num, (show ∃ r, _ = r * r from ⟨21, by norm_num⟩), Or.inr (Or.inr (Or.inr (show ∃ r, _ = r * r from ⟨0, by norm_num⟩)))⟩
    · exact ⟨3, 39, 0, 75, by norm_num, (show ∃ r, _ = r * r from ⟨51, by norm_num⟩), Or.inr (Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨0, by norm_num⟩)))⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨9, 31, 24, 10, by norm_num, (show ∃ r, _ = r * r from ⟨57, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨3, by norm_num⟩)⟩
    · exact ⟨1, 4, 17, 83, by norm_num, (show ∃ r, _ = r * r from ⟨31, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 5, 22, 36, by norm_num, (show ∃ r, _ = r * r from ⟨23, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 29, 12, 79, by norm_num, (show ∃ r, _ = r * r from ⟨31, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 7, 0, 42, by norm_num, (show ∃ r, _ = r * r from ⟨21, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨2, 14, 0, 84, by norm_num, (show ∃ r, _ = r * r from ⟨42, by norm_num⟩), Or.inr (Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨0, by norm_num⟩)))⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨3, 36, 5, 22, by norm_num, (show ∃ r, _ = r * r from ⟨33, by norm_num⟩), Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨6, by norm_num⟩))⟩
    · exact ⟨1, 1, 83, 20, by norm_num, (show ∃ r, _ = r * r from ⟨28, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 33, 26, 8, by norm_num, (show ∃ r, _ = r * r from ⟨19, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 81, 19, 20, by norm_num, (show ∃ r, _ = r * r from ⟨24, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨3, 19, 38, 4, by norm_num, (show ∃ r, _ = r * r from ⟨33, by norm_num⟩), Or.inr (Or.inr (Or.inr (show ∃ r, _ = r * r from ⟨2, by norm_num⟩)))⟩
    · exact ⟨1, 0, 73, 45, by norm_num, (show ∃ r, _ = r * r from ⟨31, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 7, 40, 14, by norm_num, (show ∃ r, _ = r * r from ⟨21, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨6, 84, 16, 2, by norm_num, (show ∃ r, _ = r * r from ⟨48, by norm_num⟩), Or.inr (Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨4, by norm_num⟩)))⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 3, 20, 38, by norm_num, (show ∃ r, _ = r * r from ⟨23, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 25, 67, 48, by norm_num, (show ∃ r, _ = r * r from ⟨32, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 9, 42, 4, by norm_num, (show ∃ r, _ = r * r from ⟨19, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 9, 12, 85, by norm_num, (show ∃ r, _ = r * r from ⟨31, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 2, 29, 32, by norm_num, (show ∃ r, _ = r * r from ⟨23, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨2, 4, 58, 64, by norm_num, (show ∃ r, _ = r * r from ⟨46, by norm_num⟩), Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨2, by norm_num⟩))⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 4, 31, 30, by norm_num, (show ∃ r, _ = r * r from ⟨23, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 7, 69, 52, by norm_num, (show ∃ r, _ = r * r from ⟨32, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 0, 27, 34, by norm_num, (show ∃ r, _ = r * r from ⟨23, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 39, 61, 48, by norm_num, (show ∃ r, _ = r * r from ⟨32, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 38, 20, 7, by norm_num, (show ∃ r, _ = r * r from ⟨18, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 25, 8, 83, by norm_num, (show ∃ r, _ = r * r from ⟨31, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 4, 6, 43, by norm_num, (show ∃ r, _ = r * r from ⟨22, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨9, 9, 12, 85, by norm_num, (show ∃ r, _ = r * r from ⟨93, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨3, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 6, 33, 28, by norm_num, (show ∃ r, _ = r * r from ⟨23, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨3, 35, 80, 1, by norm_num, (show ∃ r, _ = r * r from ⟨45, by norm_num⟩), Or.inr (Or.inr (Or.inr (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)))⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨3, 42, 11, 4, by norm_num, (show ∃ r, _ = r * r from ⟨27, by norm_num⟩), Or.inr (Or.inr (Or.inr (show ∃ r, _ = r * r from ⟨2, by norm_num⟩)))⟩
    · exact ⟨1, 47, 29, 68, by norm_num, (show ∃ r, _ = r * r from ⟨32, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 1, 18, 40, by norm_num, (show ∃ r, _ = r * r from ⟨23, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 9, 56, 67, by norm_num, (show ∃ r, _ = r * r from ⟨33, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 42, 0, 13, by norm_num, (show ∃ r, _ = r * r from ⟨16, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 0, 13, 87, by norm_num, (show ∃ r, _ = r * r from ⟨31, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 2, 44, 1, by norm_num, (show ∃ r, _ = r * r from ⟨18, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 5, 52, 71, by norm_num, (show ∃ r, _ = r * r from ⟨33, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨5, 36, 11, 22, by norm_num, (show ∃ r, _ = r * r from ⟨45, by norm_num⟩), Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨6, by norm_num⟩))⟩
    · exact ⟨7, 59, 60, 25, by norm_num, (show ∃ r, _ = r * r from ⟨77, by norm_num⟩), Or.inr (Or.inr (Or.inr (show ∃ r, _ = r * r from ⟨5, by norm_num⟩)))⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 12, 42, 7, by norm_num, (show ∃ r, _ = r * r from ⟨20, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 72, 25, 45, by norm_num, (show ∃ r, _ = r * r from ⟨29, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 8, 35, 26, by norm_num, (show ∃ r, _ = r * r from ⟨23, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 1, 88, 11, by norm_num, (show ∃ r, _ = r * r from ⟨27, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 28, 10, 33, by norm_num, (show ∃ r, _ = r * r from ⟨22, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 23, 85, 12, by norm_num, (show ∃ r, _ = r * r from ⟨28, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 24, 6, 37, by norm_num, (show ∃ r, _ = r * r from ⟨22, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 1, 48, 75, by norm_num, (show ∃ r, _ = r * r from ⟨33, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨1, 9, 42, 12, by norm_num, (show ∃ r, _ = r * r from ⟨21, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
    · exact ⟨1, 4, 61, 65, by norm_num, (show ∃ r, _ = r * r from ⟨33, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨5, 0, 10, 43, by norm_num, (show ∃ r, _ = r * r from ⟨50, by norm_num⟩), Or.inr (Or.inl (show ∃ r, _ = r * r from ⟨0, by norm_num⟩))⟩
    · exact ⟨1, 8, 81, 37, by norm_num, (show ∃ r, _ = r * r from ⟨31, by norm_num⟩), Or.inl (show ∃ r, _ = r * r from ⟨1, by norm_num⟩)⟩
  · omega
