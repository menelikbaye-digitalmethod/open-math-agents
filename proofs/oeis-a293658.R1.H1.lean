import OMAReductions.R_oeis_a293658_R1

-- Step oeis-a293658.R1.H1: 3121 の 5 進の桁は [1, 4, 4, 4, 4]（下位から）。
-- 5 通りの巡回シフト 3121, 1249, 2749, 3049, 3109 はすべて素数で、桁 1 と 4 が混在する。

open OMA.S_oeis_a293658

theorem OMA.solution : OMA.R_oeis_a293658_R1.H1 := by
  have hd : Nat.digits 5 3121 = [1, 4, 4, 4, 4] := by norm_num
  refine ⟨fun k => ?_, fun h => ?_⟩
  · -- rotate は長さ 5 を法として周期的
    rw [hd, ← List.rotate_mod]
    have hj : k % ([1, 4, 4, 4, 4] : List ℕ).length < 5 := Nat.mod_lt _ (by norm_num)
    generalize k % ([1, 4, 4, 4, 4] : List ℕ).length = j at hj ⊢
    interval_cases j <;> norm_num [List.rotate, Nat.ofDigits]
  · unfold HasEqualDigits at h
    rw [hd] at h
    exact absurd (h 1 (by simp) 4 (by simp)) (by norm_num)
