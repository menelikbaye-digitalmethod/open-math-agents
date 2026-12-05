import OMAStatements.S_oeis_a323741
import Mathlib

open OMA.S_oeis_a323741

theorem OMA.solution : type_of% @OMA.S_oeis_a323741.main := by
  refine ⟨fun hL n hn => ?_, fun hO n hn => ?_⟩
  · obtain ⟨p, hp, h1, h2⟩ := hL (2 * n) (by omega)
    have hG : p ≤ Nat.findGreatest Nat.Prime ((2 * n + 1) ^ 2 - 1) :=
      Nat.le_findGreatest (by omega) hp
    have hle : Nat.findGreatest Nat.Prime ((2 * n + 1) ^ 2 - 1) ≤ (2 * n + 1) ^ 2 - 1 :=
      Nat.findGreatest_le _
    unfold a
    have e1 : (2 * n + 1) ^ 2 = 4 * (n * n) + 4 * n + 1 := by ring
    have e2 : (2 * n) ^ 2 = 4 * (n * n) := by ring
    rw [e1] at hG hle h2 ⊢
    rw [e2] at h1
    generalize n * n = s at *
    omega
  · obtain ⟨⟨p, hp, h1, h2⟩, -⟩ := hO (2 * n + 1) (by omega)
    have hG : p ≤ Nat.findGreatest Nat.Prime ((2 * n + 1) ^ 2 - 1) :=
      Nat.le_findGreatest (by omega) hp
    have hle : Nat.findGreatest Nat.Prime ((2 * n + 1) ^ 2 - 1) ≤ (2 * n + 1) ^ 2 - 1 :=
      Nat.findGreatest_le _
    unfold a
    have e1 : (2 * n + 1) ^ 2 = 4 * (n * n) + 4 * n + 1 := by ring
    have e2 : (2 * n + 1) * (2 * n + 1 - 1) = 4 * (n * n) + 2 * n := by
      rw [Nat.add_sub_cancel]; ring
    rw [e1] at hG hle h2 ⊢
    rw [e2] at h1
    generalize n * n = s at *
    omega
