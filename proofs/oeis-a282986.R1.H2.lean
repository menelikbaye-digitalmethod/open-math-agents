import OMAReductions.R_oeis_a282986_R1
import Mathlib

open OMA.S_oeis_a282986 Finset

private def rows : ℕ → Array ℕ
  | 0 => #[1]
  | 1 => #[2, 1]
  | 2 => #[4, 2, 1]
  | 3 => #[9, 4, 2, 1]
  | 4 => #[18, 11, 4, 2, 1]
  | 5 => #[36, 16, 9, 4, 2, 1]
  | 6 => #[75, 47, 22, 11, 4, 2, 1]
  | 7 => #[145, 66, 32, 16, 9, 4, 2, 1]
  | 8 => #[300, 188, 95, 47, 22, 11, 4, 2, 1]
  | 9 => #[579, 267, 140, 70, 32, 16, 9, 4, 2, 1]
  | 10 => #[1213, 760, 369, 187, 95, 47, 22, 11, 4, 2, 1]
  | 11 => #[2334, 1079, 551, 273, 139, 70, 32, 16, 9, 4, 2, 1]
  | 12 => #[4804, 3010, 1513, 748, 368, 188, 95, 47, 22, 11, 4, 2, 1]
  | 13 => #[9273, 4284, 2270, 1095, 551, 275, 140, 70, 32, 16, 9, 4, 2, 1]
  | 14 => #[19410, 12187, 5892, 3066, 1499, 744, 377, 187, 95, 47, 22, 11, 4, 2, 1]
  | 15 => #[37348, 17256, 8817, 4354, 2180, 1095, 551, 273, 139, 70, 32, 16, 9, 4, 2, 1]
  | 16 => #[76883, 48135, 24222, 12028, 6013, 3000, 1497, 748, 368, 188, 95, 47, 22, 11, 4, 2, 1]
  | 17 => #[148393, 68602, 36324, 17435, 8762, 4375, 2182, 1095, 551, 275, 140, 70, 32, 16, 9, 4, 2, 1]
  | 18 => #[310532, 194976, 94209, 49088, 24048, 12018, 6008, 3002, 1499, 744, 377, 187, 95, 47, 22, 11, 4, 2, 1]
  | 19 => #[597627, 276191, 141310, 69695, 35023, 17517, 8759, 4374, 2180, 1095, 551, 273, 139, 70, 32, 16, 9, 4, 2, 1]
  | 20 => #[1230097, 770058, 387100, 192398, 96149, 48000, 24000, 12024, 6009, 3000, 1497, 748, 368, 188, 95, 47, 22, 11, 4, 2, 1]
  | 21 => #[2374372, 1097704, 581625, 278630, 140132, 70015, 35007, 17479, 8758, 4375, 2182, 1095, 551, 275, 140, 70, 32, 16, 9, 4, 2, 1]
  | 22 => #[4968531, 3119823, 1507430, 786330, 384665, 192292, 96007, 48026, 24040, 12026, 6008, 3002, 1499, 744, 377, 187, 95, 47, 22, 11, 4, 2, 1]
  | 23 => #[9561889, 4419002, 2260784, 1114210, 560358, 280287, 140024, 70002, 34951, 17509, 8759, 4374, 2180, 1095, 551, 273, 139, 70, 32, 16, 9, 4, 2, 1]
  | 24 => #[19681356, 12320972, 6193359, 3080095, 1538904, 768256, 384599, 192014, 96056, 48088, 24008, 12024, 6009, 3000, 1497, 748, 368, 188, 95, 47, 22, 11, 4, 2, 1]
  | 25 => #[37990195, 17563443, 9305908, 4456488, 2240551, 1119743, 559520, 280032, 140007, 69895, 34983, 17479, 8758, 4375, 2182, 1095, 551, 275, 140, 70, 32, 16, 9, 4, 2, 1]
  | 26 => #[79496909, 49917644, 24117443, 12582851, 6156240, 3076640, 1536543, 768159, 384024, 192123, 96027, 48026, 24040, 12026, 6008, 3002, 1499, 744, 377, 187, 95, 47, 22, 11, 4, 2, 1]
  | 27 => #[152990002, 70703411, 36175676, 17825980, 8962575, 4484559, 2240480, 1120104, 560103, 280020, 140004, 69990, 34951, 17509, 8759, 4374, 2180, 1095, 551, 273, 139, 70, 32, 16, 9, 4, 2, 1]
  | 28 => #[314902220, 197134028, 99090643, 49282891, 24624628, 12292144, 6153567, 3072535, 1536344, 768139, 384091, 192024, 96056, 48088, 24008, 12024, 6009, 3000, 1497, 748, 368, 188, 95, 47, 22, 11, 4, 2, 1]
  | 29 => #[607844659, 281016627, 148897572, 71303200, 35852291, 17915791, 8951936, 4480224, 2240039, 1120036, 560036, 280039, 140023, 69895, 34983, 17479, 8758, 4375, 2182, 1095, 551, 275, 140, 70, 32, 16, 9, 4, 2, 1]
  | 30 => #[1271953101, 798684876, 385876187, 201326591, 98500604, 49225848, 24585087, 12290847, 6145496, 3072731, 1536283, 768152, 384027, 192123, 96027, 48026, 24040, 12026, 6008, 3002, 1499, 744, 377, 187, 95, 47, 22, 11, 4, 2, 1]
  | 31 => #[2447845682, 1131252019, 578813696, 285212888, 143401083, 71753651, 35847320, 17920232, 8960039, 4480036, 2240100, 1120103, 560100, 280021, 140004, 69990, 34951, 17509, 8759, 4374, 2180, 1095, 551, 273, 139, 70, 32, 16, 9, 4, 2, 1]
  | 32 => #[5038429900, 3154147020, 1585447167, 788529031, 393994004, 196673540, 98456391, 49161999, 24582104, 12291035, 6145435, 3072536, 1536347, 768138, 384091, 192024, 96056, 48088, 24008, 12024, 6009, 3000, 1497, 748, 368, 188, 95, 47, 22, 11, 4, 2, 1]
  | 33 => #[9725511987, 4496263475, 2382364420, 1140850808, 573636843, 286654459, 143232184, 71682800, 35840807, 17920420, 8960100, 4480231, 2240036, 1120036, 560036, 280039, 140023, 69895, 34983, 17479, 8758, 4375, 2182, 1095, 551, 275, 140, 70, 32, 16, 9, 4, 2, 1]
  | 34 => #[20351252173, 12778960588, 6174015739, 3221225351, 1576009540, 787611812, 393359639, 196655663, 98327640, 49163931, 24581915, 12290968, 6145499, 3072731, 1536283, 768152, 384027, 192123, 96027, 48026, 24040, 12026, 6008, 3002, 1499, 744, 377, 187, 95, 47, 22, 11, 4, 2, 1]
  | 35 => #[39165536562, 18100029747, 9261022976, 4563402808, 2294415419, 1148059163, 573558464, 286724544, 143362439, 71681124, 35840612, 17920359, 8960164, 4480037, 2240100, 1120103, 560100, 280021, 140004, 69990, 34951, 17509, 8759, 4374, 2180, 1095, 551, 273, 139, 70, 32, 16, 9, 4, 2, 1]
  | 36 => #[80614872780, 50466354892, 25367150847, 12616466375, 6303907796, 3146777060, 1575297087, 786589375, 393311800, 196656027, 98327963, 49163800, 24581915, 12291034, 6145435, 3072536, 1536347, 768138, 384091, 192024, 96056, 48088, 24008, 12024, 6009, 3000, 1497, 748, 368, 188, 95, 47, 22, 11, 4, 2, 1]
  | 37 => #[155608189235, 71940213043, 38117834564, 18253611192, 9178186123, 4586470923, 2291728324, 1146919256, 573448663, 286724196, 143362148, 71681255, 35840740, 17920356, 8960100, 4480231, 2240036, 1120036, 560036, 280039, 140023, 69895, 34983, 17479, 8758, 4375, 2182, 1095, 551, 275, 140, 70, 32, 16, 9, 4, 2, 1]
  | _ => #[]

private def grid (t i j : ℕ) : Bool :=
  if i+j ≤ t then ((rows t)[i]!).testBit j else decide (0 < t)

private def prev (n : ℕ) : ℕ := if n = 0 then 1 else n-1

private def gridNext (t i j : ℕ) : Bool :=
  (541 : ℕ).testBit ((grid t i j).toNat + 2 * ((grid t (i+1) j).toNat +
    (grid t (prev i) j).toNat + (grid t i (j+1)).toNat + (grid t i (prev j)).toNat))

private theorem rowStep0 : ∀ i j : Fin 2, i.val+j.val ≤ 1 →
    grid 1 i.val j.val = gridNext 0 i.val j.val := by decide +kernel

private theorem rowStep1 : ∀ i j : Fin 3, i.val+j.val ≤ 2 →
    grid 2 i.val j.val = gridNext 1 i.val j.val := by decide +kernel

private theorem rowStep2 : ∀ i j : Fin 4, i.val+j.val ≤ 3 →
    grid 3 i.val j.val = gridNext 2 i.val j.val := by decide +kernel

private theorem rowStep3 : ∀ i j : Fin 5, i.val+j.val ≤ 4 →
    grid 4 i.val j.val = gridNext 3 i.val j.val := by decide +kernel

private theorem rowStep4 : ∀ i j : Fin 6, i.val+j.val ≤ 5 →
    grid 5 i.val j.val = gridNext 4 i.val j.val := by decide +kernel

private theorem rowStep5 : ∀ i j : Fin 7, i.val+j.val ≤ 6 →
    grid 6 i.val j.val = gridNext 5 i.val j.val := by decide +kernel

private theorem rowStep6 : ∀ i j : Fin 8, i.val+j.val ≤ 7 →
    grid 7 i.val j.val = gridNext 6 i.val j.val := by decide +kernel

private theorem rowStep7 : ∀ i j : Fin 9, i.val+j.val ≤ 8 →
    grid 8 i.val j.val = gridNext 7 i.val j.val := by decide +kernel

private theorem rowStep8 : ∀ i j : Fin 10, i.val+j.val ≤ 9 →
    grid 9 i.val j.val = gridNext 8 i.val j.val := by decide +kernel

private theorem rowStep9 : ∀ i j : Fin 11, i.val+j.val ≤ 10 →
    grid 10 i.val j.val = gridNext 9 i.val j.val := by decide +kernel

private theorem rowStep10 : ∀ i j : Fin 12, i.val+j.val ≤ 11 →
    grid 11 i.val j.val = gridNext 10 i.val j.val := by decide +kernel

private theorem rowStep11 : ∀ i j : Fin 13, i.val+j.val ≤ 12 →
    grid 12 i.val j.val = gridNext 11 i.val j.val := by decide +kernel

private theorem rowStep12 : ∀ i j : Fin 14, i.val+j.val ≤ 13 →
    grid 13 i.val j.val = gridNext 12 i.val j.val := by decide +kernel

private theorem rowStep13 : ∀ i j : Fin 15, i.val+j.val ≤ 14 →
    grid 14 i.val j.val = gridNext 13 i.val j.val := by decide +kernel

private theorem rowStep14 : ∀ i j : Fin 16, i.val+j.val ≤ 15 →
    grid 15 i.val j.val = gridNext 14 i.val j.val := by decide +kernel

private theorem rowStep15 : ∀ i j : Fin 17, i.val+j.val ≤ 16 →
    grid 16 i.val j.val = gridNext 15 i.val j.val := by decide +kernel

private theorem rowStep16 : ∀ i j : Fin 18, i.val+j.val ≤ 17 →
    grid 17 i.val j.val = gridNext 16 i.val j.val := by decide +kernel

private theorem rowStep17 : ∀ i j : Fin 19, i.val+j.val ≤ 18 →
    grid 18 i.val j.val = gridNext 17 i.val j.val := by decide +kernel

private theorem rowStep18 : ∀ i j : Fin 20, i.val+j.val ≤ 19 →
    grid 19 i.val j.val = gridNext 18 i.val j.val := by decide +kernel

private theorem rowStep19 : ∀ i j : Fin 21, i.val+j.val ≤ 20 →
    grid 20 i.val j.val = gridNext 19 i.val j.val := by decide +kernel

private theorem rowStep20 : ∀ i j : Fin 22, i.val+j.val ≤ 21 →
    grid 21 i.val j.val = gridNext 20 i.val j.val := by decide +kernel

private theorem rowStep21 : ∀ i j : Fin 23, i.val+j.val ≤ 22 →
    grid 22 i.val j.val = gridNext 21 i.val j.val := by decide +kernel

private theorem rowStep22 : ∀ i j : Fin 24, i.val+j.val ≤ 23 →
    grid 23 i.val j.val = gridNext 22 i.val j.val := by decide +kernel

private theorem rowStep23 : ∀ i j : Fin 25, i.val+j.val ≤ 24 →
    grid 24 i.val j.val = gridNext 23 i.val j.val := by decide +kernel

private theorem rowStep24 : ∀ i j : Fin 26, i.val+j.val ≤ 25 →
    grid 25 i.val j.val = gridNext 24 i.val j.val := by decide +kernel

private theorem rowStep25 : ∀ i j : Fin 27, i.val+j.val ≤ 26 →
    grid 26 i.val j.val = gridNext 25 i.val j.val := by decide +kernel

private theorem rowStep26 : ∀ i j : Fin 28, i.val+j.val ≤ 27 →
    grid 27 i.val j.val = gridNext 26 i.val j.val := by decide +kernel

private theorem rowStep27 : ∀ i j : Fin 29, i.val+j.val ≤ 28 →
    grid 28 i.val j.val = gridNext 27 i.val j.val := by decide +kernel

private theorem rowStep28 : ∀ i j : Fin 30, i.val+j.val ≤ 29 →
    grid 29 i.val j.val = gridNext 28 i.val j.val := by decide +kernel

private theorem rowStep29 : ∀ i j : Fin 31, i.val+j.val ≤ 30 →
    grid 30 i.val j.val = gridNext 29 i.val j.val := by decide +kernel

private theorem rowStep30 : ∀ i j : Fin 32, i.val+j.val ≤ 31 →
    grid 31 i.val j.val = gridNext 30 i.val j.val := by decide +kernel

private theorem rowStep31 : ∀ i j : Fin 33, i.val+j.val ≤ 32 →
    grid 32 i.val j.val = gridNext 31 i.val j.val := by decide +kernel

private theorem rowStep32 : ∀ i j : Fin 34, i.val+j.val ≤ 33 →
    grid 33 i.val j.val = gridNext 32 i.val j.val := by decide +kernel

private theorem rowStep33 : ∀ i j : Fin 35, i.val+j.val ≤ 34 →
    grid 34 i.val j.val = gridNext 33 i.val j.val := by decide +kernel

private theorem rowStep34 : ∀ i j : Fin 36, i.val+j.val ≤ 35 →
    grid 35 i.val j.val = gridNext 34 i.val j.val := by decide +kernel

private theorem rowStep35 : ∀ i j : Fin 37, i.val+j.val ≤ 36 →
    grid 36 i.val j.val = gridNext 35 i.val j.val := by decide +kernel

private theorem rowStep36 : ∀ i j : Fin 38, i.val+j.val ≤ 37 →
    grid 37 i.val j.val = gridNext 36 i.val j.val := by decide +kernel

private theorem grid_step (t i j : ℕ) (ht : t < 37) (h : i+j ≤ t+1) :
    grid (t+1) i j = gridNext t i j := by
  interval_cases t
  · exact rowStep0 ⟨i,by omega⟩ ⟨j,by omega⟩ h
  · exact rowStep1 ⟨i,by omega⟩ ⟨j,by omega⟩ h
  · exact rowStep2 ⟨i,by omega⟩ ⟨j,by omega⟩ h
  · exact rowStep3 ⟨i,by omega⟩ ⟨j,by omega⟩ h
  · exact rowStep4 ⟨i,by omega⟩ ⟨j,by omega⟩ h
  · exact rowStep5 ⟨i,by omega⟩ ⟨j,by omega⟩ h
  · exact rowStep6 ⟨i,by omega⟩ ⟨j,by omega⟩ h
  · exact rowStep7 ⟨i,by omega⟩ ⟨j,by omega⟩ h
  · exact rowStep8 ⟨i,by omega⟩ ⟨j,by omega⟩ h
  · exact rowStep9 ⟨i,by omega⟩ ⟨j,by omega⟩ h
  · exact rowStep10 ⟨i,by omega⟩ ⟨j,by omega⟩ h
  · exact rowStep11 ⟨i,by omega⟩ ⟨j,by omega⟩ h
  · exact rowStep12 ⟨i,by omega⟩ ⟨j,by omega⟩ h
  · exact rowStep13 ⟨i,by omega⟩ ⟨j,by omega⟩ h
  · exact rowStep14 ⟨i,by omega⟩ ⟨j,by omega⟩ h
  · exact rowStep15 ⟨i,by omega⟩ ⟨j,by omega⟩ h
  · exact rowStep16 ⟨i,by omega⟩ ⟨j,by omega⟩ h
  · exact rowStep17 ⟨i,by omega⟩ ⟨j,by omega⟩ h
  · exact rowStep18 ⟨i,by omega⟩ ⟨j,by omega⟩ h
  · exact rowStep19 ⟨i,by omega⟩ ⟨j,by omega⟩ h
  · exact rowStep20 ⟨i,by omega⟩ ⟨j,by omega⟩ h
  · exact rowStep21 ⟨i,by omega⟩ ⟨j,by omega⟩ h
  · exact rowStep22 ⟨i,by omega⟩ ⟨j,by omega⟩ h
  · exact rowStep23 ⟨i,by omega⟩ ⟨j,by omega⟩ h
  · exact rowStep24 ⟨i,by omega⟩ ⟨j,by omega⟩ h
  · exact rowStep25 ⟨i,by omega⟩ ⟨j,by omega⟩ h
  · exact rowStep26 ⟨i,by omega⟩ ⟨j,by omega⟩ h
  · exact rowStep27 ⟨i,by omega⟩ ⟨j,by omega⟩ h
  · exact rowStep28 ⟨i,by omega⟩ ⟨j,by omega⟩ h
  · exact rowStep29 ⟨i,by omega⟩ ⟨j,by omega⟩ h
  · exact rowStep30 ⟨i,by omega⟩ ⟨j,by omega⟩ h
  · exact rowStep31 ⟨i,by omega⟩ ⟨j,by omega⟩ h
  · exact rowStep32 ⟨i,by omega⟩ ⟨j,by omega⟩ h
  · exact rowStep33 ⟨i,by omega⟩ ⟨j,by omega⟩ h
  · exact rowStep34 ⟨i,by omega⟩ ⟨j,by omega⟩ h
  · exact rowStep35 ⟨i,by omega⟩ ⟨j,by omega⟩ h
  · exact rowStep36 ⟨i,by omega⟩ ⟨j,by omega⟩ h

private theorem reflect_first (t : ℕ) (i j : ℤ) : cell 541 t (-i) j = cell 541 t i j := by
  induction t generalizing i j with
  | zero => simp [cell]
  | succ t ih =>
    simp only [cell]
    rw [show -i+1 = -(i-1) by omega, show -i-1 = -(i+1) by omega, ih, ih, ih, ih, ih]
    congr 1
    omega

private theorem reflect_second (t : ℕ) (i j : ℤ) : cell 541 t i (-j) = cell 541 t i j := by
  induction t generalizing i j with
  | zero => simp [cell]
  | succ t ih =>
    simp only [cell]
    rw [show -j+1 = -(j-1) by omega, show -j-1 = -(j+1) by omega, ih, ih, ih, ih, ih]
    congr 1
    omega

private theorem reflected (t : ℕ) (i j : ℤ) :
    cell 541 t i j = cell 541 t i.natAbs j.natAbs := by
  rcases Int.natAbs_eq i with hi | hi <;> rcases Int.natAbs_eq j with hj | hj
  · conv_lhs => rw [hi, hj]
  · conv_lhs => rw [hi, hj]
    exact reflect_second _ _ _
  · conv_lhs => rw [hi, hj]
    exact reflect_first _ _ _
  · conv_lhs => rw [hi, hj]
    rw [reflect_first, reflect_second]

private theorem cell_out (t : ℕ) (i j : ℤ) (h : t < i.natAbs+j.natAbs) :
    cell 541 t i j = decide (0 < t) := by
  induction t generalizing i j with
  | zero =>
    have hn : ¬(i = 0 ∧ j = 0) := by omega
    simp [cell, hn]
  | succ t ih =>
    rw [cell]
    dsimp only
    rw [ih i j (by omega), ih (i+1) j (by omega), ih (i-1) j (by omega),
      ih i (j+1) (by omega), ih i (j-1) (by omega)]
    cases t <;> simp only [Nat.zero_lt_succ, decide_true] <;> decide

private theorem prev_eq (i : ℕ) : ((i : ℤ) - 1).natAbs = prev i := by
  unfold prev
  split <;> omega

private theorem grid_correct (t : ℕ) (ht : t < 38) (i j : ℕ) :
    cell 541 t i j = grid t i j := by
  induction t generalizing i j with
  | zero =>
    by_cases h : i+j ≤ 0
    · have hi : i = 0 := by omega
      have hj : j = 0 := by omega
      subst i
      subst j
      decide
    · simp [cell, grid, h]
      omega
  | succ t ih =>
    by_cases h : i+j ≤ t+1
    · rw [grid_step t i j (by omega) h, cell]
      dsimp only
      rw [show (i:ℤ)+1 = ((i+1:ℕ):ℤ) by simp, show (j:ℤ)+1 = ((j+1:ℕ):ℤ) by simp]
      rw [reflected t ((i:ℤ)-1) j, reflected t i ((j:ℤ)-1)]
      simp only [Int.natAbs_natCast, prev_eq]
      simp only [ih (by omega), gridNext]
    · rw [cell_out (t+1) (i:ℤ) (j:ℤ) (by simpa using (not_le.mp h)), grid, if_neg h]

private def score (n : ℕ) : ℤ :=
  ∑ k ∈ range (n+1), if grid n (n-k) 0 then (2:ℤ)^(n-k) else 0

private theorem scores : ∀ n : Fin 38,
    score n.val = ([1, 2, 4, 9, 18, 36, 75, 145, 300, 579, 1213, 2334, 4804, 9273, 19410, 37348, 76883, 148393, 310532, 597627, 1230097, 2374372, 4968531, 9561889, 19681356, 37990195, 79496909, 152990002, 314902220, 607844659, 1271953101, 2447845682, 5038429900, 9725511987, 20351252173, 39165536562, 80614872780, 155608189235] : List ℤ).getD n.val 0 := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a282986_R1.H2 := by
  intro n hn
  have he : a n = score n := by
    unfold a score
    apply sum_congr rfl
    intro k hk
    have hkn := Nat.le_of_lt_succ (mem_range.mp hk)
    have h : ((k:ℤ)-(n:ℤ)).natAbs = n-k := by omega
    rw [reflected, h, Int.natAbs_zero, grid_correct _ hn]
  rw [he]
  exact scores ⟨n,hn⟩