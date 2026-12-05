import OMAReductions.R_oeis_a236374_R1

/-! Step H1: explicit witnesses `k` for every `32 <= n <= 100`; the prime values are small. -/

namespace OMA.A236374H1
open OMA.S_oeis_a236374

theorem g32 : Good 32 8 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 8 + Nat.totient (32 - 8)) / 8 - 1) * Nat.totient ((4 * Nat.totient 8 + Nat.totient (32 - 8)) / 8) - 1) = 7 := by decide
  rw [h]; norm_num

theorem w32 : ∃ k, 0 < k ∧ k < 32 ∧ Good 32 k := ⟨8, by norm_num, by norm_num, g32⟩

theorem g33 : Good 33 13 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 13 + Nat.totient (33 - 13)) / 8 - 1) * Nat.totient ((4 * Nat.totient 13 + Nat.totient (33 - 13)) / 8) - 1) = 383 := by decide
  rw [h]; norm_num

theorem w33 : ∃ k, 0 < k ∧ k < 33 ∧ Good 33 k := ⟨13, by norm_num, by norm_num, g33⟩

theorem g34 : Good 34 1 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 1 + Nat.totient (34 - 1)) / 8 - 1) * Nat.totient ((4 * Nat.totient 1 + Nat.totient (34 - 1)) / 8) - 1) = 7 := by decide
  rw [h]; norm_num

theorem w34 : ∃ k, 0 < k ∧ k < 34 ∧ Good 34 k := ⟨1, by norm_num, by norm_num, g34⟩

theorem g35 : Good 35 2 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 2 + Nat.totient (35 - 2)) / 8 - 1) * Nat.totient ((4 * Nat.totient 2 + Nat.totient (35 - 2)) / 8) - 1) = 7 := by decide
  rw [h]; norm_num

theorem w35 : ∃ k, 0 < k ∧ k < 35 ∧ Good 35 k := ⟨2, by norm_num, by norm_num, g35⟩

theorem g36 : Good 36 4 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 4 + Nat.totient (36 - 4)) / 8 - 1) * Nat.totient ((4 * Nat.totient 4 + Nat.totient (36 - 4)) / 8) - 1) = 7 := by decide
  rw [h]; norm_num

theorem w36 : ∃ k, 0 < k ∧ k < 36 ∧ Good 36 k := ⟨4, by norm_num, by norm_num, g36⟩

theorem g37 : Good 37 3 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 3 + Nat.totient (37 - 3)) / 8 - 1) * Nat.totient ((4 * Nat.totient 3 + Nat.totient (37 - 3)) / 8) - 1) = 7 := by decide
  rw [h]; norm_num

theorem w37 : ∃ k, 0 < k ∧ k < 37 ∧ Good 37 k := ⟨3, by norm_num, by norm_num, g37⟩

theorem g38 : Good 38 4 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 4 + Nat.totient (38 - 4)) / 8 - 1) * Nat.totient ((4 * Nat.totient 4 + Nat.totient (38 - 4)) / 8) - 1) = 7 := by decide
  rw [h]; norm_num

theorem w38 : ∃ k, 0 < k ∧ k < 38 ∧ Good 38 k := ⟨4, by norm_num, by norm_num, g38⟩

theorem g39 : Good 39 22 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 22 + Nat.totient (39 - 22)) / 8 - 1) * Nat.totient ((4 * Nat.totient 22 + Nat.totient (39 - 22)) / 8) - 1) = 383 := by decide
  rw [h]; norm_num

theorem w39 : ∃ k, 0 < k ∧ k < 39 ∧ Good 39 k := ⟨22, by norm_num, by norm_num, g39⟩

theorem g40 : Good 40 6 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 6 + Nat.totient (40 - 6)) / 8 - 1) * Nat.totient ((4 * Nat.totient 6 + Nat.totient (40 - 6)) / 8) - 1) = 7 := by decide
  rw [h]; norm_num

theorem w40 : ∃ k, 0 < k ∧ k < 40 ∧ Good 40 k := ⟨6, by norm_num, by norm_num, g40⟩

theorem g41 : Good 41 21 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 21 + Nat.totient (41 - 21)) / 8 - 1) * Nat.totient ((4 * Nat.totient 21 + Nat.totient (41 - 21)) / 8) - 1) = 383 := by decide
  rw [h]; norm_num

theorem w41 : ∃ k, 0 < k ∧ k < 41 ∧ Good 41 k := ⟨21, by norm_num, by norm_num, g41⟩

theorem g42 : Good 42 12 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 12 + Nat.totient (42 - 12)) / 8 - 1) * Nat.totient ((4 * Nat.totient 12 + Nat.totient (42 - 12)) / 8) - 1) = 7 := by decide
  rw [h]; norm_num

theorem w42 : ∃ k, 0 < k ∧ k < 42 ∧ Good 42 k := ⟨12, by norm_num, by norm_num, g42⟩

theorem g43 : Good 43 3 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 3 + Nat.totient (43 - 3)) / 8 - 1) * Nat.totient ((4 * Nat.totient 3 + Nat.totient (43 - 3)) / 8) - 1) = 7 := by decide
  rw [h]; norm_num

theorem w43 : ∃ k, 0 < k ∧ k < 43 ∧ Good 43 k := ⟨3, by norm_num, by norm_num, g43⟩

theorem g44 : Good 44 4 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 4 + Nat.totient (44 - 4)) / 8 - 1) * Nat.totient ((4 * Nat.totient 4 + Nat.totient (44 - 4)) / 8) - 1) = 7 := by decide
  rw [h]; norm_num

theorem w44 : ∃ k, 0 < k ∧ k < 44 ∧ Good 44 k := ⟨4, by norm_num, by norm_num, g44⟩

theorem g45 : Good 45 1 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 1 + Nat.totient (45 - 1)) / 8 - 1) * Nat.totient ((4 * Nat.totient 1 + Nat.totient (45 - 1)) / 8) - 1) = 7 := by decide
  rw [h]; norm_num

theorem w45 : ∃ k, 0 < k ∧ k < 45 ∧ Good 45 k := ⟨1, by norm_num, by norm_num, g45⟩

theorem g46 : Good 46 2 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 2 + Nat.totient (46 - 2)) / 8 - 1) * Nat.totient ((4 * Nat.totient 2 + Nat.totient (46 - 2)) / 8) - 1) = 7 := by decide
  rw [h]; norm_num

theorem w46 : ∃ k, 0 < k ∧ k < 46 ∧ Good 46 k := ⟨2, by norm_num, by norm_num, g46⟩

theorem g47 : Good 47 23 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 23 + Nat.totient (47 - 23)) / 8 - 1) * Nat.totient ((4 * Nat.totient 23 + Nat.totient (47 - 23)) / 8) - 1) = 8191 := by decide
  rw [h]; norm_num

theorem w47 : ∃ k, 0 < k ∧ k < 47 ∧ Good 47 k := ⟨23, by norm_num, by norm_num, g47⟩

theorem g48 : Good 48 28 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 28 + Nat.totient (48 - 28)) / 8 - 1) * Nat.totient ((4 * Nat.totient 28 + Nat.totient (48 - 28)) / 8) - 1) = 383 := by decide
  rw [h]; norm_num

theorem w48 : ∃ k, 0 < k ∧ k < 48 ∧ Good 48 k := ⟨28, by norm_num, by norm_num, g48⟩

theorem g49 : Good 49 8 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 8 + Nat.totient (49 - 8)) / 8 - 1) * Nat.totient ((4 * Nat.totient 8 + Nat.totient (49 - 8)) / 8) - 1) = 383 := by decide
  rw [h]; norm_num

theorem w49 : ∃ k, 0 < k ∧ k < 49 ∧ Good 49 k := ⟨8, by norm_num, by norm_num, g49⟩

theorem g50 : Good 50 15 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 15 + Nat.totient (50 - 15)) / 8 - 1) * Nat.totient ((4 * Nat.totient 15 + Nat.totient (50 - 15)) / 8) - 1) = 383 := by decide
  rw [h]; norm_num

theorem w50 : ∃ k, 0 < k ∧ k < 50 ∧ Good 50 k := ⟨15, by norm_num, by norm_num, g50⟩

theorem g51 : Good 51 1 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 1 + Nat.totient (51 - 1)) / 8 - 1) * Nat.totient ((4 * Nat.totient 1 + Nat.totient (51 - 1)) / 8) - 1) = 7 := by decide
  rw [h]; norm_num

theorem w51 : ∃ k, 0 < k ∧ k < 51 ∧ Good 51 k := ⟨1, by norm_num, by norm_num, g51⟩

theorem g52 : Good 52 2 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 2 + Nat.totient (52 - 2)) / 8 - 1) * Nat.totient ((4 * Nat.totient 2 + Nat.totient (52 - 2)) / 8) - 1) = 7 := by decide
  rw [h]; norm_num

theorem w52 : ∃ k, 0 < k ∧ k < 52 ∧ Good 52 k := ⟨2, by norm_num, by norm_num, g52⟩

theorem g53 : Good 53 12 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 12 + Nat.totient (53 - 12)) / 8 - 1) * Nat.totient ((4 * Nat.totient 12 + Nat.totient (53 - 12)) / 8) - 1) = 383 := by decide
  rw [h]; norm_num

theorem w53 : ∃ k, 0 < k ∧ k < 53 ∧ Good 53 k := ⟨12, by norm_num, by norm_num, g53⟩

theorem g54 : Good 54 6 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 6 + Nat.totient (54 - 6)) / 8 - 1) * Nat.totient ((4 * Nat.totient 6 + Nat.totient (54 - 6)) / 8) - 1) = 7 := by decide
  rw [h]; norm_num

theorem w54 : ∃ k, 0 < k ∧ k < 54 ∧ Good 54 k := ⟨6, by norm_num, by norm_num, g54⟩

theorem g55 : Good 55 2 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 2 + Nat.totient (55 - 2)) / 8 - 1) * Nat.totient ((4 * Nat.totient 2 + Nat.totient (55 - 2)) / 8) - 1) = 383 := by decide
  rw [h]; norm_num

theorem w55 : ∃ k, 0 < k ∧ k < 55 ∧ Good 55 k := ⟨2, by norm_num, by norm_num, g55⟩

theorem g56 : Good 56 22 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 22 + Nat.totient (56 - 22)) / 8 - 1) * Nat.totient ((4 * Nat.totient 22 + Nat.totient (56 - 22)) / 8) - 1) = 383 := by decide
  rw [h]; norm_num

theorem w56 : ∃ k, 0 < k ∧ k < 56 ∧ Good 56 k := ⟨22, by norm_num, by norm_num, g56⟩

theorem g57 : Good 57 42 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 42 + Nat.totient (57 - 42)) / 8 - 1) * Nat.totient ((4 * Nat.totient 42 + Nat.totient (57 - 42)) / 8) - 1) = 383 := by decide
  rw [h]; norm_num

theorem w57 : ∃ k, 0 < k ∧ k < 57 ∧ Good 57 k := ⟨42, by norm_num, by norm_num, g57⟩

theorem g58 : Good 58 7 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 7 + Nat.totient (58 - 7)) / 8 - 1) * Nat.totient ((4 * Nat.totient 7 + Nat.totient (58 - 7)) / 8) - 1) = 383 := by decide
  rw [h]; norm_num

theorem w58 : ∃ k, 0 < k ∧ k < 58 ∧ Good 58 k := ⟨7, by norm_num, by norm_num, g58⟩

theorem g59 : Good 59 11 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 11 + Nat.totient (59 - 11)) / 8 - 1) * Nat.totient ((4 * Nat.totient 11 + Nat.totient (59 - 11)) / 8) - 1) = 383 := by decide
  rw [h]; norm_num

theorem w59 : ∃ k, 0 < k ∧ k < 59 ∧ Good 59 k := ⟨11, by norm_num, by norm_num, g59⟩

theorem g60 : Good 60 5 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 5 + Nat.totient (60 - 5)) / 8 - 1) * Nat.totient ((4 * Nat.totient 5 + Nat.totient (60 - 5)) / 8) - 1) = 383 := by decide
  rw [h]; norm_num

theorem w60 : ∃ k, 0 < k ∧ k < 60 ∧ Good 60 k := ⟨5, by norm_num, by norm_num, g60⟩

theorem g61 : Good 61 16 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 16 + Nat.totient (61 - 16)) / 8 - 1) * Nat.totient ((4 * Nat.totient 16 + Nat.totient (61 - 16)) / 8) - 1) = 383 := by decide
  rw [h]; norm_num

theorem w61 : ∃ k, 0 < k ∧ k < 61 ∧ Good 61 k := ⟨16, by norm_num, by norm_num, g61⟩

theorem g62 : Good 62 22 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 22 + Nat.totient (62 - 22)) / 8 - 1) * Nat.totient ((4 * Nat.totient 22 + Nat.totient (62 - 22)) / 8) - 1) = 383 := by decide
  rw [h]; norm_num

theorem w62 : ∃ k, 0 < k ∧ k < 62 ∧ Good 62 k := ⟨22, by norm_num, by norm_num, g62⟩

theorem g63 : Good 63 3 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 3 + Nat.totient (63 - 3)) / 8 - 1) * Nat.totient ((4 * Nat.totient 3 + Nat.totient (63 - 3)) / 8) - 1) = 7 := by decide
  rw [h]; norm_num

theorem w63 : ∃ k, 0 < k ∧ k < 63 ∧ Good 63 k := ⟨3, by norm_num, by norm_num, g63⟩

theorem g64 : Good 64 4 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 4 + Nat.totient (64 - 4)) / 8 - 1) * Nat.totient ((4 * Nat.totient 4 + Nat.totient (64 - 4)) / 8) - 1) = 7 := by decide
  rw [h]; norm_num

theorem w64 : ∃ k, 0 < k ∧ k < 64 ∧ Good 64 k := ⟨4, by norm_num, by norm_num, g64⟩

theorem g65 : Good 65 10 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 10 + Nat.totient (65 - 10)) / 8 - 1) * Nat.totient ((4 * Nat.totient 10 + Nat.totient (65 - 10)) / 8) - 1) = 383 := by decide
  rw [h]; norm_num

theorem w65 : ∃ k, 0 < k ∧ k < 65 ∧ Good 65 k := ⟨10, by norm_num, by norm_num, g65⟩

theorem g66 : Good 66 6 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 6 + Nat.totient (66 - 6)) / 8 - 1) * Nat.totient ((4 * Nat.totient 6 + Nat.totient (66 - 6)) / 8) - 1) = 7 := by decide
  rw [h]; norm_num

theorem w66 : ∃ k, 0 < k ∧ k < 66 ∧ Good 66 k := ⟨6, by norm_num, by norm_num, g66⟩

theorem g67 : Good 67 1 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 1 + Nat.totient (67 - 1)) / 8 - 1) * Nat.totient ((4 * Nat.totient 1 + Nat.totient (67 - 1)) / 8) - 1) = 7 := by decide
  rw [h]; norm_num

theorem w67 : ∃ k, 0 < k ∧ k < 67 ∧ Good 67 k := ⟨1, by norm_num, by norm_num, g67⟩

theorem g68 : Good 68 2 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 2 + Nat.totient (68 - 2)) / 8 - 1) * Nat.totient ((4 * Nat.totient 2 + Nat.totient (68 - 2)) / 8) - 1) = 7 := by decide
  rw [h]; norm_num

theorem w68 : ∃ k, 0 < k ∧ k < 68 ∧ Good 68 k := ⟨2, by norm_num, by norm_num, g68⟩

theorem g69 : Good 69 4 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 4 + Nat.totient (69 - 4)) / 8 - 1) * Nat.totient ((4 * Nat.totient 4 + Nat.totient (69 - 4)) / 8) - 1) = 383 := by decide
  rw [h]; norm_num

theorem w69 : ∃ k, 0 < k ∧ k < 69 ∧ Good 69 k := ⟨4, by norm_num, by norm_num, g69⟩

theorem g70 : Good 70 22 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 22 + Nat.totient (70 - 22)) / 8 - 1) * Nat.totient ((4 * Nat.totient 22 + Nat.totient (70 - 22)) / 8) - 1) = 383 := by decide
  rw [h]; norm_num

theorem w70 : ∃ k, 0 < k ∧ k < 70 ∧ Good 70 k := ⟨22, by norm_num, by norm_num, g70⟩

theorem g71 : Good 71 6 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 6 + Nat.totient (71 - 6)) / 8 - 1) * Nat.totient ((4 * Nat.totient 6 + Nat.totient (71 - 6)) / 8) - 1) = 383 := by decide
  rw [h]; norm_num

theorem w71 : ∃ k, 0 < k ∧ k < 71 ∧ Good 71 k := ⟨6, by norm_num, by norm_num, g71⟩

theorem g72 : Good 72 16 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 16 + Nat.totient (72 - 16)) / 8 - 1) * Nat.totient ((4 * Nat.totient 16 + Nat.totient (72 - 16)) / 8) - 1) = 383 := by decide
  rw [h]; norm_num

theorem w72 : ∃ k, 0 < k ∧ k < 72 ∧ Good 72 k := ⟨16, by norm_num, by norm_num, g72⟩

theorem g73 : Good 73 9 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 9 + Nat.totient (73 - 9)) / 8 - 1) * Nat.totient ((4 * Nat.totient 9 + Nat.totient (73 - 9)) / 8) - 1) = 383 := by decide
  rw [h]; norm_num

theorem w73 : ∃ k, 0 < k ∧ k < 73 ∧ Good 73 k := ⟨9, by norm_num, by norm_num, g73⟩

theorem g74 : Good 74 23 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 23 + Nat.totient (74 - 23)) / 8 - 1) * Nat.totient ((4 * Nat.totient 23 + Nat.totient (74 - 23)) / 8) - 1) = 131071 := by decide
  rw [h]; norm_num

theorem w74 : ∃ k, 0 < k ∧ k < 74 ∧ Good 74 k := ⟨23, by norm_num, by norm_num, g74⟩

theorem g75 : Good 75 7 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 7 + Nat.totient (75 - 7)) / 8 - 1) * Nat.totient ((4 * Nat.totient 7 + Nat.totient (75 - 7)) / 8) - 1) = 383 := by decide
  rw [h]; norm_num

theorem w75 : ∃ k, 0 < k ∧ k < 75 ∧ Good 75 k := ⟨7, by norm_num, by norm_num, g75⟩

theorem g76 : Good 76 20 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 20 + Nat.totient (76 - 20)) / 8 - 1) * Nat.totient ((4 * Nat.totient 20 + Nat.totient (76 - 20)) / 8) - 1) = 383 := by decide
  rw [h]; norm_num

theorem w76 : ∃ k, 0 < k ∧ k < 76 ∧ Good 76 k := ⟨20, by norm_num, by norm_num, g76⟩

theorem g77 : Good 77 9 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 9 + Nat.totient (77 - 9)) / 8 - 1) * Nat.totient ((4 * Nat.totient 9 + Nat.totient (77 - 9)) / 8) - 1) = 383 := by decide
  rw [h]; norm_num

theorem w77 : ∃ k, 0 < k ∧ k < 77 ∧ Good 77 k := ⟨9, by norm_num, by norm_num, g77⟩

theorem g78 : Good 78 14 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 14 + Nat.totient (78 - 14)) / 8 - 1) * Nat.totient ((4 * Nat.totient 14 + Nat.totient (78 - 14)) / 8) - 1) = 383 := by decide
  rw [h]; norm_num

theorem w78 : ∃ k, 0 < k ∧ k < 78 ∧ Good 78 k := ⟨14, by norm_num, by norm_num, g78⟩

theorem g79 : Good 79 27 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 27 + Nat.totient (79 - 27)) / 8 - 1) * Nat.totient ((4 * Nat.totient 27 + Nat.totient (79 - 27)) / 8) - 1) = 8191 := by decide
  rw [h]; norm_num

theorem w79 : ∃ k, 0 < k ∧ k < 79 ∧ Good 79 k := ⟨27, by norm_num, by norm_num, g79⟩

theorem g80 : Good 80 5 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 5 + Nat.totient (80 - 5)) / 8 - 1) * Nat.totient ((4 * Nat.totient 5 + Nat.totient (80 - 5)) / 8) - 1) = 383 := by decide
  rw [h]; norm_num

theorem w80 : ∃ k, 0 < k ∧ k < 80 ∧ Good 80 k := ⟨5, by norm_num, by norm_num, g80⟩

theorem g81 : Good 81 17 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 17 + Nat.totient (81 - 17)) / 8 - 1) * Nat.totient ((4 * Nat.totient 17 + Nat.totient (81 - 17)) / 8) - 1) = 8191 := by decide
  rw [h]; norm_num

theorem w81 : ∃ k, 0 < k ∧ k < 81 ∧ Good 81 k := ⟨17, by norm_num, by norm_num, g81⟩

theorem g82 : Good 82 14 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 14 + Nat.totient (82 - 14)) / 8 - 1) * Nat.totient ((4 * Nat.totient 14 + Nat.totient (82 - 14)) / 8) - 1) = 383 := by decide
  rw [h]; norm_num

theorem w82 : ∃ k, 0 < k ∧ k < 82 ∧ Good 82 k := ⟨14, by norm_num, by norm_num, g82⟩

theorem g83 : Good 83 8 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 8 + Nat.totient (83 - 8)) / 8 - 1) * Nat.totient ((4 * Nat.totient 8 + Nat.totient (83 - 8)) / 8) - 1) = 383 := by decide
  rw [h]; norm_num

theorem w83 : ∃ k, 0 < k ∧ k < 83 ∧ Good 83 k := ⟨8, by norm_num, by norm_num, g83⟩

theorem g84 : Good 84 44 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 44 + Nat.totient (84 - 44)) / 8 - 1) * Nat.totient ((4 * Nat.totient 44 + Nat.totient (84 - 44)) / 8) - 1) = 8191 := by decide
  rw [h]; norm_num

theorem w84 : ∃ k, 0 < k ∧ k < 84 ∧ Good 84 k := ⟨44, by norm_num, by norm_num, g84⟩

theorem g85 : Good 85 10 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 10 + Nat.totient (85 - 10)) / 8 - 1) * Nat.totient ((4 * Nat.totient 10 + Nat.totient (85 - 10)) / 8) - 1) = 383 := by decide
  rw [h]; norm_num

theorem w85 : ∃ k, 0 < k ∧ k < 85 ∧ Good 85 k := ⟨10, by norm_num, by norm_num, g85⟩

theorem g86 : Good 86 16 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 16 + Nat.totient (86 - 16)) / 8 - 1) * Nat.totient ((4 * Nat.totient 16 + Nat.totient (86 - 16)) / 8) - 1) = 383 := by decide
  rw [h]; norm_num

theorem w86 : ∃ k, 0 < k ∧ k < 86 ∧ Good 86 k := ⟨16, by norm_num, by norm_num, g86⟩

theorem g87 : Good 87 5 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 5 + Nat.totient (87 - 5)) / 8 - 1) * Nat.totient ((4 * Nat.totient 5 + Nat.totient (87 - 5)) / 8) - 1) = 383 := by decide
  rw [h]; norm_num

theorem w87 : ∃ k, 0 < k ∧ k < 87 ∧ Good 87 k := ⟨5, by norm_num, by norm_num, g87⟩

theorem g88 : Good 88 16 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 16 + Nat.totient (88 - 16)) / 8 - 1) * Nat.totient ((4 * Nat.totient 16 + Nat.totient (88 - 16)) / 8) - 1) = 383 := by decide
  rw [h]; norm_num

theorem w88 : ∃ k, 0 < k ∧ k < 88 ∧ Good 88 k := ⟨16, by norm_num, by norm_num, g88⟩

theorem g89 : Good 89 9 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 9 + Nat.totient (89 - 9)) / 8 - 1) * Nat.totient ((4 * Nat.totient 9 + Nat.totient (89 - 9)) / 8) - 1) = 383 := by decide
  rw [h]; norm_num

theorem w89 : ∃ k, 0 < k ∧ k < 89 ∧ Good 89 k := ⟨9, by norm_num, by norm_num, g89⟩

theorem g90 : Good 90 8 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 8 + Nat.totient (90 - 8)) / 8 - 1) * Nat.totient ((4 * Nat.totient 8 + Nat.totient (90 - 8)) / 8) - 1) = 383 := by decide
  rw [h]; norm_num

theorem w90 : ∃ k, 0 < k ∧ k < 90 ∧ Good 90 k := ⟨8, by norm_num, by norm_num, g90⟩

theorem g91 : Good 91 18 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 18 + Nat.totient (91 - 18)) / 8 - 1) * Nat.totient ((4 * Nat.totient 18 + Nat.totient (91 - 18)) / 8) - 1) = 8191 := by decide
  rw [h]; norm_num

theorem w91 : ∃ k, 0 < k ∧ k < 91 ∧ Good 91 k := ⟨18, by norm_num, by norm_num, g91⟩

theorem g92 : Good 92 10 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 10 + Nat.totient (92 - 10)) / 8 - 1) * Nat.totient ((4 * Nat.totient 10 + Nat.totient (92 - 10)) / 8) - 1) = 383 := by decide
  rw [h]; norm_num

theorem w92 : ∃ k, 0 < k ∧ k < 92 ∧ Good 92 k := ⟨10, by norm_num, by norm_num, g92⟩

theorem g93 : Good 93 5 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 5 + Nat.totient (93 - 5)) / 8 - 1) * Nat.totient ((4 * Nat.totient 5 + Nat.totient (93 - 5)) / 8) - 1) = 383 := by decide
  rw [h]; norm_num

theorem w93 : ∃ k, 0 < k ∧ k < 93 ∧ Good 93 k := ⟨5, by norm_num, by norm_num, g93⟩

theorem g94 : Good 94 12 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 12 + Nat.totient (94 - 12)) / 8 - 1) * Nat.totient ((4 * Nat.totient 12 + Nat.totient (94 - 12)) / 8) - 1) = 383 := by decide
  rw [h]; norm_num

theorem w94 : ∃ k, 0 < k ∧ k < 94 ∧ Good 94 k := ⟨12, by norm_num, by norm_num, g94⟩

theorem g95 : Good 95 6 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 6 + Nat.totient (95 - 6)) / 8 - 1) * Nat.totient ((4 * Nat.totient 6 + Nat.totient (95 - 6)) / 8) - 1) = 8191 := by decide
  rw [h]; norm_num

theorem w95 : ∃ k, 0 < k ∧ k < 95 ∧ Good 95 k := ⟨6, by norm_num, by norm_num, g95⟩

theorem g96 : Good 96 8 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 8 + Nat.totient (96 - 8)) / 8 - 1) * Nat.totient ((4 * Nat.totient 8 + Nat.totient (96 - 8)) / 8) - 1) = 383 := by decide
  rw [h]; norm_num

theorem w96 : ∃ k, 0 < k ∧ k < 96 ∧ Good 96 k := ⟨8, by norm_num, by norm_num, g96⟩

theorem g97 : Good 97 17 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 17 + Nat.totient (97 - 17)) / 8 - 1) * Nat.totient ((4 * Nat.totient 17 + Nat.totient (97 - 17)) / 8) - 1) = 8191 := by decide
  rw [h]; norm_num

theorem w97 : ∃ k, 0 < k ∧ k < 97 ∧ Good 97 k := ⟨17, by norm_num, by norm_num, g97⟩

theorem g98 : Good 98 10 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 10 + Nat.totient (98 - 10)) / 8 - 1) * Nat.totient ((4 * Nat.totient 10 + Nat.totient (98 - 10)) / 8) - 1) = 383 := by decide
  rw [h]; norm_num

theorem w98 : ∃ k, 0 < k ∧ k < 98 ∧ Good 98 k := ⟨10, by norm_num, by norm_num, g98⟩

theorem g99 : Good 99 15 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 15 + Nat.totient (99 - 15)) / 8 - 1) * Nat.totient ((4 * Nat.totient 15 + Nat.totient (99 - 15)) / 8) - 1) = 383 := by decide
  rw [h]; norm_num

theorem w99 : ∃ k, 0 < k ∧ k < 99 ∧ Good 99 k := ⟨15, by norm_num, by norm_num, g99⟩

theorem g100 : Good 100 12 := by
  unfold Good
  refine ⟨by decide, ?_⟩
  have h : (2 ^ ((4 * Nat.totient 12 + Nat.totient (100 - 12)) / 8 - 1) * Nat.totient ((4 * Nat.totient 12 + Nat.totient (100 - 12)) / 8) - 1) = 383 := by decide
  rw [h]; norm_num

theorem w100 : ∃ k, 0 < k ∧ k < 100 ∧ Good 100 k := ⟨12, by norm_num, by norm_num, g100⟩

end OMA.A236374H1

open OMA.A236374H1 in
theorem OMA.solution : OMA.R_oeis_a236374_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · exact w32
  · exact w33
  · exact w34
  · exact w35
  · exact w36
  · exact w37
  · exact w38
  · exact w39
  · exact w40
  · exact w41
  · exact w42
  · exact w43
  · exact w44
  · exact w45
  · exact w46
  · exact w47
  · exact w48
  · exact w49
  · exact w50
  · exact w51
  · exact w52
  · exact w53
  · exact w54
  · exact w55
  · exact w56
  · exact w57
  · exact w58
  · exact w59
  · exact w60
  · exact w61
  · exact w62
  · exact w63
  · exact w64
  · exact w65
  · exact w66
  · exact w67
  · exact w68
  · exact w69
  · exact w70
  · exact w71
  · exact w72
  · exact w73
  · exact w74
  · exact w75
  · exact w76
  · exact w77
  · exact w78
  · exact w79
  · exact w80
  · exact w81
  · exact w82
  · exact w83
  · exact w84
  · exact w85
  · exact w86
  · exact w87
  · exact w88
  · exact w89
  · exact w90
  · exact w91
  · exact w92
  · exact w93
  · exact w94
  · exact w95
  · exact w96
  · exact w97
  · exact w98
  · exact w99
  · exact w100
