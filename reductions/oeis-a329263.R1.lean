import OMAStatements.S_oeis_a329263

/-!
Reduction oeis-a329263.R1 (the map n -> n/8 if 8 | n, else 8 (floor(n/8) + n + 1)).

Every value of an orbit from n >= 1 is >= 1, and 1 is the target.  By strong induction it
suffices that every orbit from n >= 2 drops below its start.  This descent is proved here for
multiples of 8 (one step) and, by uniform chains of at most 5 steps, for 105 of the
448 classes of n mod 512 not divisible by 8.  The remaining 343 classes are grouped by n mod 8
into H1 to H4.
-/

namespace OMA.R_oeis_a329263_R1

open OMA.S_oeis_a329263

/-- Descent for the classes with n = 1, 2 (mod 8) not settled here. -/
def H1 : Prop := ∀ y : ℕ, 2 ≤ y → (y % 512 ∈ ([1, 2, 9, 10, 17, 25, 26, 33, 34, 41, 50, 57, 58, 65, 66, 73, 74, 82, 89, 90, 97, 98, 105, 114, 121, 122, 129, 130, 137, 145, 146, 153, 154, 161, 162, 169, 178, 185, 186, 193, 194, 202, 209, 210, 217, 218, 225, 226, 242, 249, 250, 257, 265, 266, 273, 274, 281, 282, 289, 297, 306, 313, 314, 322, 329, 330, 337, 338, 345, 346, 354, 361, 370, 377, 385, 386, 393, 394, 401, 402, 409, 417, 418, 425, 434, 442, 449, 450, 457, 458, 465, 466, 474, 481, 482, 489, 505, 506] : List ℕ)) →
  ∃ k : ℕ, (f^[k]) y < y

/-- Descent for the classes with n = 3, 4 (mod 8) not settled here. -/
def H2 : Prop := ∀ y : ℕ, 2 ≤ y → (y % 512 ∈ ([3, 4, 11, 19, 20, 27, 36, 44, 51, 52, 59, 60, 67, 68, 76, 83, 84, 91, 107, 108, 115, 116, 123, 124, 131, 139, 140, 147, 148, 155, 164, 171, 172, 179, 180, 187, 188, 196, 203, 204, 211, 212, 219, 228, 235, 236, 243, 244, 251, 259, 260, 267, 268, 275, 276, 283, 292, 299, 300, 307, 308, 316, 323, 324, 331, 332, 339, 340, 356, 363, 364, 371, 379, 380, 387, 388, 395, 396, 403, 411, 420, 427, 428, 436, 443, 444, 451, 452, 459, 460, 468, 475, 484, 491, 499, 500, 507, 508] : List ℕ)) →
  ∃ k : ℕ, (f^[k]) y < y

/-- Descent for the classes with n = 5, 6 (mod 8) not settled here. -/
def H3 : Prop := ∀ y : ℕ, 2 ≤ y → (y % 512 ∈ ([5, 13, 22, 29, 30, 38, 45, 46, 53, 54, 61, 62, 70, 77, 86, 93, 101, 102, 109, 110, 117, 118, 125, 133, 134, 141, 150, 158, 165, 166, 173, 174, 181, 182, 190, 197, 198, 205, 221, 222, 229, 230, 237, 238, 245, 253, 254, 261, 262, 269, 278, 285, 286, 293, 294, 301, 302, 310, 317, 318, 325, 326, 333, 342, 349, 350, 357, 358, 365, 373, 374, 381, 382, 389, 390, 397, 406, 413, 414, 421, 422, 430, 437, 438, 445, 446, 453, 454, 470, 477, 478, 485, 493, 494, 501, 502, 509, 510] : List ℕ)) →
  ∃ k : ℕ, (f^[k]) y < y

/-- Descent for the classes with n = 7 (mod 8) not settled here. -/
def H4 : Prop := ∀ y : ℕ, 2 ≤ y → (y % 512 ∈ ([15, 23, 39, 47, 55, 79, 87, 95, 103, 111, 119, 127, 143, 159, 167, 175, 191, 207, 215, 223, 231, 239, 247, 255, 279, 287, 295, 311, 319, 335, 343, 351, 359, 367, 375, 383, 399, 407, 415, 431, 439, 447, 463, 471, 479, 487, 495, 503, 511] : List ℕ)) →
  ∃ k : ℕ, (f^[k]) y < y

lemma s_val (y v : ℕ) (h : (y % 8 = 0 ∧ 8 * v = y) ∨ (y % 8 ≠ 0 ∧ v = 8 * (y / 8 + y + 1))) : f y = v := by
  unfold f
  split_ifs <;> omega

lemma f_pos (y : ℕ) (hy : 1 ≤ y) : 1 ≤ f y := by
  unfold f
  split_ifs <;> omega

lemma iter_pos (k y : ℕ) (hy : 1 ≤ y) : 1 ≤ (f^[k]) y := by
  induction k with
  | zero => exact hy
  | succ k ih => rw [Function.iterate_succ_apply']; exact f_pos _ ih

lemma desc_zero (y : ℕ) (h : y % 8 = 0) (hy : 1 ≤ y) : ∃ k : ℕ, (f^[k]) y < y :=
  ⟨1, by rw [show (f^[1]) y = f y from rfl, s_val y (y / 8) (by omega)]; omega⟩

lemma desc_6 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 6) < 512 * t + 6 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 6) (4608 * t + 56) (by omega),
    s_val (4608 * t + 56) (576 * t + 7) (by omega),
    s_val (576 * t + 7) (5184 * t + 64) (by omega),
    s_val (5184 * t + 64) (648 * t + 8) (by omega),
    s_val (648 * t + 8) (81 * t + 1) (by omega)]
  omega

lemma desc_7 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 7) < 512 * t + 7 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 7) (4608 * t + 64) (by omega),
    s_val (4608 * t + 64) (576 * t + 8) (by omega),
    s_val (576 * t + 8) (72 * t + 1) (by omega)]
  omega

lemma desc_12 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 12) < 512 * t + 12 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 12) (4608 * t + 112) (by omega),
    s_val (4608 * t + 112) (576 * t + 14) (by omega),
    s_val (576 * t + 14) (5184 * t + 128) (by omega),
    s_val (5184 * t + 128) (648 * t + 16) (by omega),
    s_val (648 * t + 16) (81 * t + 2) (by omega)]
  omega

lemma desc_14 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 14) < 512 * t + 14 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 14) (4608 * t + 128) (by omega),
    s_val (4608 * t + 128) (576 * t + 16) (by omega),
    s_val (576 * t + 16) (72 * t + 2) (by omega)]
  omega

lemma desc_18 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 18) < 512 * t + 18 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 18) (4608 * t + 168) (by omega),
    s_val (4608 * t + 168) (576 * t + 21) (by omega),
    s_val (576 * t + 21) (5184 * t + 192) (by omega),
    s_val (5184 * t + 192) (648 * t + 24) (by omega),
    s_val (648 * t + 24) (81 * t + 3) (by omega)]
  omega

lemma desc_21 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 21) < 512 * t + 21 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 21) (4608 * t + 192) (by omega),
    s_val (4608 * t + 192) (576 * t + 24) (by omega),
    s_val (576 * t + 24) (72 * t + 3) (by omega)]
  omega

lemma desc_28 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 28) < 512 * t + 28 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 28) (4608 * t + 256) (by omega),
    s_val (4608 * t + 256) (576 * t + 32) (by omega),
    s_val (576 * t + 32) (72 * t + 4) (by omega)]
  omega

lemma desc_31 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 31) < 512 * t + 31 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 31) (4608 * t + 280) (by omega),
    s_val (4608 * t + 280) (576 * t + 35) (by omega),
    s_val (576 * t + 35) (5184 * t + 320) (by omega),
    s_val (5184 * t + 320) (648 * t + 40) (by omega),
    s_val (648 * t + 40) (81 * t + 5) (by omega)]
  omega

lemma desc_35 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 35) < 512 * t + 35 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 35) (4608 * t + 320) (by omega),
    s_val (4608 * t + 320) (576 * t + 40) (by omega),
    s_val (576 * t + 40) (72 * t + 5) (by omega)]
  omega

lemma desc_37 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 37) < 512 * t + 37 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 37) (4608 * t + 336) (by omega),
    s_val (4608 * t + 336) (576 * t + 42) (by omega),
    s_val (576 * t + 42) (5184 * t + 384) (by omega),
    s_val (5184 * t + 384) (648 * t + 48) (by omega),
    s_val (648 * t + 48) (81 * t + 6) (by omega)]
  omega

lemma desc_42 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 42) < 512 * t + 42 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 42) (4608 * t + 384) (by omega),
    s_val (4608 * t + 384) (576 * t + 48) (by omega),
    s_val (576 * t + 48) (72 * t + 6) (by omega)]
  omega

lemma desc_43 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 43) < 512 * t + 43 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 43) (4608 * t + 392) (by omega),
    s_val (4608 * t + 392) (576 * t + 49) (by omega),
    s_val (576 * t + 49) (5184 * t + 448) (by omega),
    s_val (5184 * t + 448) (648 * t + 56) (by omega),
    s_val (648 * t + 56) (81 * t + 7) (by omega)]
  omega

lemma desc_49 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 49) < 512 * t + 49 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 49) (4608 * t + 448) (by omega),
    s_val (4608 * t + 448) (576 * t + 56) (by omega),
    s_val (576 * t + 56) (72 * t + 7) (by omega)]
  omega

lemma desc_63 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 63) < 512 * t + 63 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 63) (4608 * t + 568) (by omega),
    s_val (4608 * t + 568) (576 * t + 71) (by omega),
    s_val (576 * t + 71) (5184 * t + 640) (by omega),
    s_val (5184 * t + 640) (648 * t + 80) (by omega),
    s_val (648 * t + 80) (81 * t + 10) (by omega)]
  omega

lemma desc_69 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 69) < 512 * t + 69 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 69) (4608 * t + 624) (by omega),
    s_val (4608 * t + 624) (576 * t + 78) (by omega),
    s_val (576 * t + 78) (5184 * t + 704) (by omega),
    s_val (5184 * t + 704) (648 * t + 88) (by omega),
    s_val (648 * t + 88) (81 * t + 11) (by omega)]
  omega

lemma desc_71 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 71) < 512 * t + 71 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 71) (4608 * t + 640) (by omega),
    s_val (4608 * t + 640) (576 * t + 80) (by omega),
    s_val (576 * t + 80) (72 * t + 10) (by omega)]
  omega

lemma desc_75 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 75) < 512 * t + 75 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 75) (4608 * t + 680) (by omega),
    s_val (4608 * t + 680) (576 * t + 85) (by omega),
    s_val (576 * t + 85) (5184 * t + 768) (by omega),
    s_val (5184 * t + 768) (648 * t + 96) (by omega),
    s_val (648 * t + 96) (81 * t + 12) (by omega)]
  omega

lemma desc_78 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 78) < 512 * t + 78 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 78) (4608 * t + 704) (by omega),
    s_val (4608 * t + 704) (576 * t + 88) (by omega),
    s_val (576 * t + 88) (72 * t + 11) (by omega)]
  omega

lemma desc_81 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 81) < 512 * t + 81 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 81) (4608 * t + 736) (by omega),
    s_val (4608 * t + 736) (576 * t + 92) (by omega),
    s_val (576 * t + 92) (5184 * t + 832) (by omega),
    s_val (5184 * t + 832) (648 * t + 104) (by omega),
    s_val (648 * t + 104) (81 * t + 13) (by omega)]
  omega

lemma desc_85 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 85) < 512 * t + 85 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 85) (4608 * t + 768) (by omega),
    s_val (4608 * t + 768) (576 * t + 96) (by omega),
    s_val (576 * t + 96) (72 * t + 12) (by omega)]
  omega

lemma desc_92 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 92) < 512 * t + 92 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 92) (4608 * t + 832) (by omega),
    s_val (4608 * t + 832) (576 * t + 104) (by omega),
    s_val (576 * t + 104) (72 * t + 13) (by omega)]
  omega

lemma desc_94 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 94) < 512 * t + 94 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 94) (4608 * t + 848) (by omega),
    s_val (4608 * t + 848) (576 * t + 106) (by omega),
    s_val (576 * t + 106) (5184 * t + 960) (by omega),
    s_val (5184 * t + 960) (648 * t + 120) (by omega),
    s_val (648 * t + 120) (81 * t + 15) (by omega)]
  omega

lemma desc_99 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 99) < 512 * t + 99 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 99) (4608 * t + 896) (by omega),
    s_val (4608 * t + 896) (576 * t + 112) (by omega),
    s_val (576 * t + 112) (72 * t + 14) (by omega)]
  omega

lemma desc_100 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 100) < 512 * t + 100 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 100) (4608 * t + 904) (by omega),
    s_val (4608 * t + 904) (576 * t + 113) (by omega),
    s_val (576 * t + 113) (5184 * t + 1024) (by omega),
    s_val (5184 * t + 1024) (648 * t + 128) (by omega),
    s_val (648 * t + 128) (81 * t + 16) (by omega)]
  omega

lemma desc_106 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 106) < 512 * t + 106 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 106) (4608 * t + 960) (by omega),
    s_val (4608 * t + 960) (576 * t + 120) (by omega),
    s_val (576 * t + 120) (72 * t + 15) (by omega)]
  omega

lemma desc_113 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 113) < 512 * t + 113 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 113) (4608 * t + 1024) (by omega),
    s_val (4608 * t + 1024) (576 * t + 128) (by omega),
    s_val (576 * t + 128) (72 * t + 16) (by omega)]
  omega

lemma desc_126 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 126) < 512 * t + 126 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 126) (4608 * t + 1136) (by omega),
    s_val (4608 * t + 1136) (576 * t + 142) (by omega),
    s_val (576 * t + 142) (5184 * t + 1280) (by omega),
    s_val (5184 * t + 1280) (648 * t + 160) (by omega),
    s_val (648 * t + 160) (81 * t + 20) (by omega)]
  omega

lemma desc_132 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 132) < 512 * t + 132 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 132) (4608 * t + 1192) (by omega),
    s_val (4608 * t + 1192) (576 * t + 149) (by omega),
    s_val (576 * t + 149) (5184 * t + 1344) (by omega),
    s_val (5184 * t + 1344) (648 * t + 168) (by omega),
    s_val (648 * t + 168) (81 * t + 21) (by omega)]
  omega

lemma desc_135 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 135) < 512 * t + 135 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 135) (4608 * t + 1216) (by omega),
    s_val (4608 * t + 1216) (576 * t + 152) (by omega),
    s_val (576 * t + 152) (72 * t + 19) (by omega)]
  omega

lemma desc_138 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 138) < 512 * t + 138 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 138) (4608 * t + 1248) (by omega),
    s_val (4608 * t + 1248) (576 * t + 156) (by omega),
    s_val (576 * t + 156) (5184 * t + 1408) (by omega),
    s_val (5184 * t + 1408) (648 * t + 176) (by omega),
    s_val (648 * t + 176) (81 * t + 22) (by omega)]
  omega

lemma desc_142 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 142) < 512 * t + 142 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 142) (4608 * t + 1280) (by omega),
    s_val (4608 * t + 1280) (576 * t + 160) (by omega),
    s_val (576 * t + 160) (72 * t + 20) (by omega)]
  omega

lemma desc_149 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 149) < 512 * t + 149 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 149) (4608 * t + 1344) (by omega),
    s_val (4608 * t + 1344) (576 * t + 168) (by omega),
    s_val (576 * t + 168) (72 * t + 21) (by omega)]
  omega

lemma desc_151 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 151) < 512 * t + 151 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 151) (4608 * t + 1360) (by omega),
    s_val (4608 * t + 1360) (576 * t + 170) (by omega),
    s_val (576 * t + 170) (5184 * t + 1536) (by omega),
    s_val (5184 * t + 1536) (648 * t + 192) (by omega),
    s_val (648 * t + 192) (81 * t + 24) (by omega)]
  omega

lemma desc_156 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 156) < 512 * t + 156 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 156) (4608 * t + 1408) (by omega),
    s_val (4608 * t + 1408) (576 * t + 176) (by omega),
    s_val (576 * t + 176) (72 * t + 22) (by omega)]
  omega

lemma desc_157 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 157) < 512 * t + 157 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 157) (4608 * t + 1416) (by omega),
    s_val (4608 * t + 1416) (576 * t + 177) (by omega),
    s_val (576 * t + 177) (5184 * t + 1600) (by omega),
    s_val (5184 * t + 1600) (648 * t + 200) (by omega),
    s_val (648 * t + 200) (81 * t + 25) (by omega)]
  omega

lemma desc_163 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 163) < 512 * t + 163 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 163) (4608 * t + 1472) (by omega),
    s_val (4608 * t + 1472) (576 * t + 184) (by omega),
    s_val (576 * t + 184) (72 * t + 23) (by omega)]
  omega

lemma desc_170 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 170) < 512 * t + 170 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 170) (4608 * t + 1536) (by omega),
    s_val (4608 * t + 1536) (576 * t + 192) (by omega),
    s_val (576 * t + 192) (72 * t + 24) (by omega)]
  omega

lemma desc_177 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 177) < 512 * t + 177 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 177) (4608 * t + 1600) (by omega),
    s_val (4608 * t + 1600) (576 * t + 200) (by omega),
    s_val (576 * t + 200) (72 * t + 25) (by omega)]
  omega

lemma desc_183 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 183) < 512 * t + 183 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 183) (4608 * t + 1648) (by omega),
    s_val (4608 * t + 1648) (576 * t + 206) (by omega),
    s_val (576 * t + 206) (5184 * t + 1856) (by omega),
    s_val (5184 * t + 1856) (648 * t + 232) (by omega),
    s_val (648 * t + 232) (81 * t + 29) (by omega)]
  omega

lemma desc_189 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 189) < 512 * t + 189 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 189) (4608 * t + 1704) (by omega),
    s_val (4608 * t + 1704) (576 * t + 213) (by omega),
    s_val (576 * t + 213) (5184 * t + 1920) (by omega),
    s_val (5184 * t + 1920) (648 * t + 240) (by omega),
    s_val (648 * t + 240) (81 * t + 30) (by omega)]
  omega

lemma desc_195 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 195) < 512 * t + 195 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 195) (4608 * t + 1760) (by omega),
    s_val (4608 * t + 1760) (576 * t + 220) (by omega),
    s_val (576 * t + 220) (5184 * t + 1984) (by omega),
    s_val (5184 * t + 1984) (648 * t + 248) (by omega),
    s_val (648 * t + 248) (81 * t + 31) (by omega)]
  omega

lemma desc_199 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 199) < 512 * t + 199 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 199) (4608 * t + 1792) (by omega),
    s_val (4608 * t + 1792) (576 * t + 224) (by omega),
    s_val (576 * t + 224) (72 * t + 28) (by omega)]
  omega

lemma desc_201 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 201) < 512 * t + 201 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 201) (4608 * t + 1816) (by omega),
    s_val (4608 * t + 1816) (576 * t + 227) (by omega),
    s_val (576 * t + 227) (5184 * t + 2048) (by omega),
    s_val (5184 * t + 2048) (648 * t + 256) (by omega),
    s_val (648 * t + 256) (81 * t + 32) (by omega)]
  omega

lemma desc_206 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 206) < 512 * t + 206 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 206) (4608 * t + 1856) (by omega),
    s_val (4608 * t + 1856) (576 * t + 232) (by omega),
    s_val (576 * t + 232) (72 * t + 29) (by omega)]
  omega

lemma desc_213 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 213) < 512 * t + 213 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 213) (4608 * t + 1920) (by omega),
    s_val (4608 * t + 1920) (576 * t + 240) (by omega),
    s_val (576 * t + 240) (72 * t + 30) (by omega)]
  omega

lemma desc_214 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 214) < 512 * t + 214 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 214) (4608 * t + 1928) (by omega),
    s_val (4608 * t + 1928) (576 * t + 241) (by omega),
    s_val (576 * t + 241) (5184 * t + 2176) (by omega),
    s_val (5184 * t + 2176) (648 * t + 272) (by omega),
    s_val (648 * t + 272) (81 * t + 34) (by omega)]
  omega

lemma desc_220 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 220) < 512 * t + 220 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 220) (4608 * t + 1984) (by omega),
    s_val (4608 * t + 1984) (576 * t + 248) (by omega),
    s_val (576 * t + 248) (72 * t + 31) (by omega)]
  omega

lemma desc_227 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 227) < 512 * t + 227 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 227) (4608 * t + 2048) (by omega),
    s_val (4608 * t + 2048) (576 * t + 256) (by omega),
    s_val (576 * t + 256) (72 * t + 32) (by omega)]
  omega

lemma desc_233 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 233) < 512 * t + 233 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 233) (4608 * t + 2104) (by omega),
    s_val (4608 * t + 2104) (576 * t + 263) (by omega),
    s_val (576 * t + 263) (5184 * t + 2368) (by omega),
    s_val (5184 * t + 2368) (648 * t + 296) (by omega),
    s_val (648 * t + 296) (81 * t + 37) (by omega)]
  omega

lemma desc_234 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 234) < 512 * t + 234 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 234) (4608 * t + 2112) (by omega),
    s_val (4608 * t + 2112) (576 * t + 264) (by omega),
    s_val (576 * t + 264) (72 * t + 33) (by omega)]
  omega

lemma desc_241 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 241) < 512 * t + 241 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 241) (4608 * t + 2176) (by omega),
    s_val (4608 * t + 2176) (576 * t + 272) (by omega),
    s_val (576 * t + 272) (72 * t + 34) (by omega)]
  omega

lemma desc_246 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 246) < 512 * t + 246 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 246) (4608 * t + 2216) (by omega),
    s_val (4608 * t + 2216) (576 * t + 277) (by omega),
    s_val (576 * t + 277) (5184 * t + 2496) (by omega),
    s_val (5184 * t + 2496) (648 * t + 312) (by omega),
    s_val (648 * t + 312) (81 * t + 39) (by omega)]
  omega

lemma desc_252 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 252) < 512 * t + 252 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 252) (4608 * t + 2272) (by omega),
    s_val (4608 * t + 2272) (576 * t + 284) (by omega),
    s_val (576 * t + 284) (5184 * t + 2560) (by omega),
    s_val (5184 * t + 2560) (648 * t + 320) (by omega),
    s_val (648 * t + 320) (81 * t + 40) (by omega)]
  omega

lemma desc_258 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 258) < 512 * t + 258 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 258) (4608 * t + 2328) (by omega),
    s_val (4608 * t + 2328) (576 * t + 291) (by omega),
    s_val (576 * t + 291) (5184 * t + 2624) (by omega),
    s_val (5184 * t + 2624) (648 * t + 328) (by omega),
    s_val (648 * t + 328) (81 * t + 41) (by omega)]
  omega

lemma desc_263 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 263) < 512 * t + 263 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 263) (4608 * t + 2368) (by omega),
    s_val (4608 * t + 2368) (576 * t + 296) (by omega),
    s_val (576 * t + 296) (72 * t + 37) (by omega)]
  omega

lemma desc_270 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 270) < 512 * t + 270 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 270) (4608 * t + 2432) (by omega),
    s_val (4608 * t + 2432) (576 * t + 304) (by omega),
    s_val (576 * t + 304) (72 * t + 38) (by omega)]
  omega

lemma desc_271 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 271) < 512 * t + 271 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 271) (4608 * t + 2440) (by omega),
    s_val (4608 * t + 2440) (576 * t + 305) (by omega),
    s_val (576 * t + 305) (5184 * t + 2752) (by omega),
    s_val (5184 * t + 2752) (648 * t + 344) (by omega),
    s_val (648 * t + 344) (81 * t + 43) (by omega)]
  omega

lemma desc_277 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 277) < 512 * t + 277 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 277) (4608 * t + 2496) (by omega),
    s_val (4608 * t + 2496) (576 * t + 312) (by omega),
    s_val (576 * t + 312) (72 * t + 39) (by omega)]
  omega

lemma desc_284 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 284) < 512 * t + 284 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 284) (4608 * t + 2560) (by omega),
    s_val (4608 * t + 2560) (576 * t + 320) (by omega),
    s_val (576 * t + 320) (72 * t + 40) (by omega)]
  omega

lemma desc_290 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 290) < 512 * t + 290 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 290) (4608 * t + 2616) (by omega),
    s_val (4608 * t + 2616) (576 * t + 327) (by omega),
    s_val (576 * t + 327) (5184 * t + 2944) (by omega),
    s_val (5184 * t + 2944) (648 * t + 368) (by omega),
    s_val (648 * t + 368) (81 * t + 46) (by omega)]
  omega

lemma desc_291 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 291) < 512 * t + 291 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 291) (4608 * t + 2624) (by omega),
    s_val (4608 * t + 2624) (576 * t + 328) (by omega),
    s_val (576 * t + 328) (72 * t + 41) (by omega)]
  omega

lemma desc_298 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 298) < 512 * t + 298 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 298) (4608 * t + 2688) (by omega),
    s_val (4608 * t + 2688) (576 * t + 336) (by omega),
    s_val (576 * t + 336) (72 * t + 42) (by omega)]
  omega

lemma desc_303 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 303) < 512 * t + 303 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 303) (4608 * t + 2728) (by omega),
    s_val (4608 * t + 2728) (576 * t + 341) (by omega),
    s_val (576 * t + 341) (5184 * t + 3072) (by omega),
    s_val (5184 * t + 3072) (648 * t + 384) (by omega),
    s_val (648 * t + 384) (81 * t + 48) (by omega)]
  omega

lemma desc_305 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 305) < 512 * t + 305 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 305) (4608 * t + 2752) (by omega),
    s_val (4608 * t + 2752) (576 * t + 344) (by omega),
    s_val (576 * t + 344) (72 * t + 43) (by omega)]
  omega

lemma desc_309 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 309) < 512 * t + 309 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 309) (4608 * t + 2784) (by omega),
    s_val (4608 * t + 2784) (576 * t + 348) (by omega),
    s_val (576 * t + 348) (5184 * t + 3136) (by omega),
    s_val (5184 * t + 3136) (648 * t + 392) (by omega),
    s_val (648 * t + 392) (81 * t + 49) (by omega)]
  omega

lemma desc_315 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 315) < 512 * t + 315 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 315) (4608 * t + 2840) (by omega),
    s_val (4608 * t + 2840) (576 * t + 355) (by omega),
    s_val (576 * t + 355) (5184 * t + 3200) (by omega),
    s_val (5184 * t + 3200) (648 * t + 400) (by omega),
    s_val (648 * t + 400) (81 * t + 50) (by omega)]
  omega

lemma desc_321 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 321) < 512 * t + 321 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 321) (4608 * t + 2896) (by omega),
    s_val (4608 * t + 2896) (576 * t + 362) (by omega),
    s_val (576 * t + 362) (5184 * t + 3264) (by omega),
    s_val (5184 * t + 3264) (648 * t + 408) (by omega),
    s_val (648 * t + 408) (81 * t + 51) (by omega)]
  omega

lemma desc_327 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 327) < 512 * t + 327 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 327) (4608 * t + 2944) (by omega),
    s_val (4608 * t + 2944) (576 * t + 368) (by omega),
    s_val (576 * t + 368) (72 * t + 46) (by omega)]
  omega

lemma desc_334 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 334) < 512 * t + 334 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 334) (4608 * t + 3008) (by omega),
    s_val (4608 * t + 3008) (576 * t + 376) (by omega),
    s_val (576 * t + 376) (72 * t + 47) (by omega)]
  omega

lemma desc_341 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 341) < 512 * t + 341 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 341) (4608 * t + 3072) (by omega),
    s_val (4608 * t + 3072) (576 * t + 384) (by omega),
    s_val (576 * t + 384) (72 * t + 48) (by omega)]
  omega

lemma desc_347 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 347) < 512 * t + 347 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 347) (4608 * t + 3128) (by omega),
    s_val (4608 * t + 3128) (576 * t + 391) (by omega),
    s_val (576 * t + 391) (5184 * t + 3520) (by omega),
    s_val (5184 * t + 3520) (648 * t + 440) (by omega),
    s_val (648 * t + 440) (81 * t + 55) (by omega)]
  omega

lemma desc_348 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 348) < 512 * t + 348 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 348) (4608 * t + 3136) (by omega),
    s_val (4608 * t + 3136) (576 * t + 392) (by omega),
    s_val (576 * t + 392) (72 * t + 49) (by omega)]
  omega

lemma desc_353 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 353) < 512 * t + 353 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 353) (4608 * t + 3184) (by omega),
    s_val (4608 * t + 3184) (576 * t + 398) (by omega),
    s_val (576 * t + 398) (5184 * t + 3584) (by omega),
    s_val (5184 * t + 3584) (648 * t + 448) (by omega),
    s_val (648 * t + 448) (81 * t + 56) (by omega)]
  omega

lemma desc_355 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 355) < 512 * t + 355 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 355) (4608 * t + 3200) (by omega),
    s_val (4608 * t + 3200) (576 * t + 400) (by omega),
    s_val (576 * t + 400) (72 * t + 50) (by omega)]
  omega

lemma desc_362 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 362) < 512 * t + 362 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 362) (4608 * t + 3264) (by omega),
    s_val (4608 * t + 3264) (576 * t + 408) (by omega),
    s_val (576 * t + 408) (72 * t + 51) (by omega)]
  omega

lemma desc_366 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 366) < 512 * t + 366 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 366) (4608 * t + 3296) (by omega),
    s_val (4608 * t + 3296) (576 * t + 412) (by omega),
    s_val (576 * t + 412) (5184 * t + 3712) (by omega),
    s_val (5184 * t + 3712) (648 * t + 464) (by omega),
    s_val (648 * t + 464) (81 * t + 58) (by omega)]
  omega

lemma desc_369 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 369) < 512 * t + 369 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 369) (4608 * t + 3328) (by omega),
    s_val (4608 * t + 3328) (576 * t + 416) (by omega),
    s_val (576 * t + 416) (72 * t + 52) (by omega)]
  omega

lemma desc_372 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 372) < 512 * t + 372 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 372) (4608 * t + 3352) (by omega),
    s_val (4608 * t + 3352) (576 * t + 419) (by omega),
    s_val (576 * t + 419) (5184 * t + 3776) (by omega),
    s_val (5184 * t + 3776) (648 * t + 472) (by omega),
    s_val (648 * t + 472) (81 * t + 59) (by omega)]
  omega

lemma desc_378 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 378) < 512 * t + 378 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 378) (4608 * t + 3408) (by omega),
    s_val (4608 * t + 3408) (576 * t + 426) (by omega),
    s_val (576 * t + 426) (5184 * t + 3840) (by omega),
    s_val (5184 * t + 3840) (648 * t + 480) (by omega),
    s_val (648 * t + 480) (81 * t + 60) (by omega)]
  omega

lemma desc_391 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 391) < 512 * t + 391 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 391) (4608 * t + 3520) (by omega),
    s_val (4608 * t + 3520) (576 * t + 440) (by omega),
    s_val (576 * t + 440) (72 * t + 55) (by omega)]
  omega

lemma desc_398 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 398) < 512 * t + 398 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 398) (4608 * t + 3584) (by omega),
    s_val (4608 * t + 3584) (576 * t + 448) (by omega),
    s_val (576 * t + 448) (72 * t + 56) (by omega)]
  omega

lemma desc_404 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 404) < 512 * t + 404 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 404) (4608 * t + 3640) (by omega),
    s_val (4608 * t + 3640) (576 * t + 455) (by omega),
    s_val (576 * t + 455) (5184 * t + 4096) (by omega),
    s_val (5184 * t + 4096) (648 * t + 512) (by omega),
    s_val (648 * t + 512) (81 * t + 64) (by omega)]
  omega

lemma desc_405 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 405) < 512 * t + 405 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 405) (4608 * t + 3648) (by omega),
    s_val (4608 * t + 3648) (576 * t + 456) (by omega),
    s_val (576 * t + 456) (72 * t + 57) (by omega)]
  omega

lemma desc_410 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 410) < 512 * t + 410 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 410) (4608 * t + 3696) (by omega),
    s_val (4608 * t + 3696) (576 * t + 462) (by omega),
    s_val (576 * t + 462) (5184 * t + 4160) (by omega),
    s_val (5184 * t + 4160) (648 * t + 520) (by omega),
    s_val (648 * t + 520) (81 * t + 65) (by omega)]
  omega

lemma desc_412 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 412) < 512 * t + 412 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 412) (4608 * t + 3712) (by omega),
    s_val (4608 * t + 3712) (576 * t + 464) (by omega),
    s_val (576 * t + 464) (72 * t + 58) (by omega)]
  omega

lemma desc_419 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 419) < 512 * t + 419 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 419) (4608 * t + 3776) (by omega),
    s_val (4608 * t + 3776) (576 * t + 472) (by omega),
    s_val (576 * t + 472) (72 * t + 59) (by omega)]
  omega

lemma desc_423 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 423) < 512 * t + 423 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 423) (4608 * t + 3808) (by omega),
    s_val (4608 * t + 3808) (576 * t + 476) (by omega),
    s_val (576 * t + 476) (5184 * t + 4288) (by omega),
    s_val (5184 * t + 4288) (648 * t + 536) (by omega),
    s_val (648 * t + 536) (81 * t + 67) (by omega)]
  omega

lemma desc_426 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 426) < 512 * t + 426 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 426) (4608 * t + 3840) (by omega),
    s_val (4608 * t + 3840) (576 * t + 480) (by omega),
    s_val (576 * t + 480) (72 * t + 60) (by omega)]
  omega

lemma desc_429 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 429) < 512 * t + 429 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 429) (4608 * t + 3864) (by omega),
    s_val (4608 * t + 3864) (576 * t + 483) (by omega),
    s_val (576 * t + 483) (5184 * t + 4352) (by omega),
    s_val (5184 * t + 4352) (648 * t + 544) (by omega),
    s_val (648 * t + 544) (81 * t + 68) (by omega)]
  omega

lemma desc_433 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 433) < 512 * t + 433 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 433) (4608 * t + 3904) (by omega),
    s_val (4608 * t + 3904) (576 * t + 488) (by omega),
    s_val (576 * t + 488) (72 * t + 61) (by omega)]
  omega

lemma desc_435 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 435) < 512 * t + 435 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 435) (4608 * t + 3920) (by omega),
    s_val (4608 * t + 3920) (576 * t + 490) (by omega),
    s_val (576 * t + 490) (5184 * t + 4416) (by omega),
    s_val (5184 * t + 4416) (648 * t + 552) (by omega),
    s_val (648 * t + 552) (81 * t + 69) (by omega)]
  omega

lemma desc_441 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 441) < 512 * t + 441 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 441) (4608 * t + 3976) (by omega),
    s_val (4608 * t + 3976) (576 * t + 497) (by omega),
    s_val (576 * t + 497) (5184 * t + 4480) (by omega),
    s_val (5184 * t + 4480) (648 * t + 560) (by omega),
    s_val (648 * t + 560) (81 * t + 70) (by omega)]
  omega

lemma desc_455 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 455) < 512 * t + 455 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 455) (4608 * t + 4096) (by omega),
    s_val (4608 * t + 4096) (576 * t + 512) (by omega),
    s_val (576 * t + 512) (72 * t + 64) (by omega)]
  omega

lemma desc_461 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 461) < 512 * t + 461 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 461) (4608 * t + 4152) (by omega),
    s_val (4608 * t + 4152) (576 * t + 519) (by omega),
    s_val (576 * t + 519) (5184 * t + 4672) (by omega),
    s_val (5184 * t + 4672) (648 * t + 584) (by omega),
    s_val (648 * t + 584) (81 * t + 73) (by omega)]
  omega

lemma desc_462 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 462) < 512 * t + 462 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 462) (4608 * t + 4160) (by omega),
    s_val (4608 * t + 4160) (576 * t + 520) (by omega),
    s_val (576 * t + 520) (72 * t + 65) (by omega)]
  omega

lemma desc_467 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 467) < 512 * t + 467 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 467) (4608 * t + 4208) (by omega),
    s_val (4608 * t + 4208) (576 * t + 526) (by omega),
    s_val (576 * t + 526) (5184 * t + 4736) (by omega),
    s_val (5184 * t + 4736) (648 * t + 592) (by omega),
    s_val (648 * t + 592) (81 * t + 74) (by omega)]
  omega

lemma desc_469 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 469) < 512 * t + 469 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 469) (4608 * t + 4224) (by omega),
    s_val (4608 * t + 4224) (576 * t + 528) (by omega),
    s_val (576 * t + 528) (72 * t + 66) (by omega)]
  omega

lemma desc_473 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 473) < 512 * t + 473 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 473) (4608 * t + 4264) (by omega),
    s_val (4608 * t + 4264) (576 * t + 533) (by omega),
    s_val (576 * t + 533) (5184 * t + 4800) (by omega),
    s_val (5184 * t + 4800) (648 * t + 600) (by omega),
    s_val (648 * t + 600) (81 * t + 75) (by omega)]
  omega

lemma desc_476 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 476) < 512 * t + 476 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 476) (4608 * t + 4288) (by omega),
    s_val (4608 * t + 4288) (576 * t + 536) (by omega),
    s_val (576 * t + 536) (72 * t + 67) (by omega)]
  omega

lemma desc_483 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 483) < 512 * t + 483 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 483) (4608 * t + 4352) (by omega),
    s_val (4608 * t + 4352) (576 * t + 544) (by omega),
    s_val (576 * t + 544) (72 * t + 68) (by omega)]
  omega

lemma desc_486 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 486) < 512 * t + 486 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 486) (4608 * t + 4376) (by omega),
    s_val (4608 * t + 4376) (576 * t + 547) (by omega),
    s_val (576 * t + 547) (5184 * t + 4928) (by omega),
    s_val (5184 * t + 4928) (648 * t + 616) (by omega),
    s_val (648 * t + 616) (81 * t + 77) (by omega)]
  omega

lemma desc_490 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 490) < 512 * t + 490 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 490) (4608 * t + 4416) (by omega),
    s_val (4608 * t + 4416) (576 * t + 552) (by omega),
    s_val (576 * t + 552) (72 * t + 69) (by omega)]
  omega

lemma desc_492 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 492) < 512 * t + 492 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 492) (4608 * t + 4432) (by omega),
    s_val (4608 * t + 4432) (576 * t + 554) (by omega),
    s_val (576 * t + 554) (5184 * t + 4992) (by omega),
    s_val (5184 * t + 4992) (648 * t + 624) (by omega),
    s_val (648 * t + 624) (81 * t + 78) (by omega)]
  omega

lemma desc_497 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 497) < 512 * t + 497 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 497) (4608 * t + 4480) (by omega),
    s_val (4608 * t + 4480) (576 * t + 560) (by omega),
    s_val (576 * t + 560) (72 * t + 70) (by omega)]
  omega

lemma desc_498 (t : ℕ) : ∃ k : ℕ, (f^[k]) (512 * t + 498) < 512 * t + 498 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512 * t + 498) (4608 * t + 4488) (by omega),
    s_val (4608 * t + 4488) (576 * t + 561) (by omega),
    s_val (576 * t + 561) (5184 * t + 5056) (by omega),
    s_val (5184 * t + 5056) (648 * t + 632) (by omega),
    s_val (648 * t + 632) (81 * t + 79) (by omega)]
  omega

lemma descent_0 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr1 : 0 ≤ r)
    (hr2 : r < 128) (h0 : r % 8 ≠ 0) (hy : 2 ≤ 512 * t + r) :
    ∃ k : ℕ, (f^[k]) (512 * t + r) < 512 * t + r := by
  interval_cases r
  · omega
  · exact h1 _ hy (by rw [show (512 * t + 1) % 512 = 1 by omega]; decide)
  · exact h1 _ hy (by rw [show (512 * t + 2) % 512 = 2 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 3) % 512 = 3 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 4) % 512 = 4 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 5) % 512 = 5 by omega]; decide)
  · exact desc_6 t
  · exact desc_7 t
  · omega
  · exact h1 _ hy (by rw [show (512 * t + 9) % 512 = 9 by omega]; decide)
  · exact h1 _ hy (by rw [show (512 * t + 10) % 512 = 10 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 11) % 512 = 11 by omega]; decide)
  · exact desc_12 t
  · exact h3 _ hy (by rw [show (512 * t + 13) % 512 = 13 by omega]; decide)
  · exact desc_14 t
  · exact h4 _ hy (by rw [show (512 * t + 15) % 512 = 15 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (512 * t + 17) % 512 = 17 by omega]; decide)
  · exact desc_18 t
  · exact h2 _ hy (by rw [show (512 * t + 19) % 512 = 19 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 20) % 512 = 20 by omega]; decide)
  · exact desc_21 t
  · exact h3 _ hy (by rw [show (512 * t + 22) % 512 = 22 by omega]; decide)
  · exact h4 _ hy (by rw [show (512 * t + 23) % 512 = 23 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (512 * t + 25) % 512 = 25 by omega]; decide)
  · exact h1 _ hy (by rw [show (512 * t + 26) % 512 = 26 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 27) % 512 = 27 by omega]; decide)
  · exact desc_28 t
  · exact h3 _ hy (by rw [show (512 * t + 29) % 512 = 29 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 30) % 512 = 30 by omega]; decide)
  · exact desc_31 t
  · omega
  · exact h1 _ hy (by rw [show (512 * t + 33) % 512 = 33 by omega]; decide)
  · exact h1 _ hy (by rw [show (512 * t + 34) % 512 = 34 by omega]; decide)
  · exact desc_35 t
  · exact h2 _ hy (by rw [show (512 * t + 36) % 512 = 36 by omega]; decide)
  · exact desc_37 t
  · exact h3 _ hy (by rw [show (512 * t + 38) % 512 = 38 by omega]; decide)
  · exact h4 _ hy (by rw [show (512 * t + 39) % 512 = 39 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (512 * t + 41) % 512 = 41 by omega]; decide)
  · exact desc_42 t
  · exact desc_43 t
  · exact h2 _ hy (by rw [show (512 * t + 44) % 512 = 44 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 45) % 512 = 45 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 46) % 512 = 46 by omega]; decide)
  · exact h4 _ hy (by rw [show (512 * t + 47) % 512 = 47 by omega]; decide)
  · omega
  · exact desc_49 t
  · exact h1 _ hy (by rw [show (512 * t + 50) % 512 = 50 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 51) % 512 = 51 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 52) % 512 = 52 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 53) % 512 = 53 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 54) % 512 = 54 by omega]; decide)
  · exact h4 _ hy (by rw [show (512 * t + 55) % 512 = 55 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (512 * t + 57) % 512 = 57 by omega]; decide)
  · exact h1 _ hy (by rw [show (512 * t + 58) % 512 = 58 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 59) % 512 = 59 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 60) % 512 = 60 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 61) % 512 = 61 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 62) % 512 = 62 by omega]; decide)
  · exact desc_63 t
  · omega
  · exact h1 _ hy (by rw [show (512 * t + 65) % 512 = 65 by omega]; decide)
  · exact h1 _ hy (by rw [show (512 * t + 66) % 512 = 66 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 67) % 512 = 67 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 68) % 512 = 68 by omega]; decide)
  · exact desc_69 t
  · exact h3 _ hy (by rw [show (512 * t + 70) % 512 = 70 by omega]; decide)
  · exact desc_71 t
  · omega
  · exact h1 _ hy (by rw [show (512 * t + 73) % 512 = 73 by omega]; decide)
  · exact h1 _ hy (by rw [show (512 * t + 74) % 512 = 74 by omega]; decide)
  · exact desc_75 t
  · exact h2 _ hy (by rw [show (512 * t + 76) % 512 = 76 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 77) % 512 = 77 by omega]; decide)
  · exact desc_78 t
  · exact h4 _ hy (by rw [show (512 * t + 79) % 512 = 79 by omega]; decide)
  · omega
  · exact desc_81 t
  · exact h1 _ hy (by rw [show (512 * t + 82) % 512 = 82 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 83) % 512 = 83 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 84) % 512 = 84 by omega]; decide)
  · exact desc_85 t
  · exact h3 _ hy (by rw [show (512 * t + 86) % 512 = 86 by omega]; decide)
  · exact h4 _ hy (by rw [show (512 * t + 87) % 512 = 87 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (512 * t + 89) % 512 = 89 by omega]; decide)
  · exact h1 _ hy (by rw [show (512 * t + 90) % 512 = 90 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 91) % 512 = 91 by omega]; decide)
  · exact desc_92 t
  · exact h3 _ hy (by rw [show (512 * t + 93) % 512 = 93 by omega]; decide)
  · exact desc_94 t
  · exact h4 _ hy (by rw [show (512 * t + 95) % 512 = 95 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (512 * t + 97) % 512 = 97 by omega]; decide)
  · exact h1 _ hy (by rw [show (512 * t + 98) % 512 = 98 by omega]; decide)
  · exact desc_99 t
  · exact desc_100 t
  · exact h3 _ hy (by rw [show (512 * t + 101) % 512 = 101 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 102) % 512 = 102 by omega]; decide)
  · exact h4 _ hy (by rw [show (512 * t + 103) % 512 = 103 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (512 * t + 105) % 512 = 105 by omega]; decide)
  · exact desc_106 t
  · exact h2 _ hy (by rw [show (512 * t + 107) % 512 = 107 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 108) % 512 = 108 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 109) % 512 = 109 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 110) % 512 = 110 by omega]; decide)
  · exact h4 _ hy (by rw [show (512 * t + 111) % 512 = 111 by omega]; decide)
  · omega
  · exact desc_113 t
  · exact h1 _ hy (by rw [show (512 * t + 114) % 512 = 114 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 115) % 512 = 115 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 116) % 512 = 116 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 117) % 512 = 117 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 118) % 512 = 118 by omega]; decide)
  · exact h4 _ hy (by rw [show (512 * t + 119) % 512 = 119 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (512 * t + 121) % 512 = 121 by omega]; decide)
  · exact h1 _ hy (by rw [show (512 * t + 122) % 512 = 122 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 123) % 512 = 123 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 124) % 512 = 124 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 125) % 512 = 125 by omega]; decide)
  · exact desc_126 t
  · exact h4 _ hy (by rw [show (512 * t + 127) % 512 = 127 by omega]; decide)

lemma descent_1 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr1 : 128 ≤ r)
    (hr2 : r < 256) (h0 : r % 8 ≠ 0) (hy : 2 ≤ 512 * t + r) :
    ∃ k : ℕ, (f^[k]) (512 * t + r) < 512 * t + r := by
  interval_cases r
  · omega
  · exact h1 _ hy (by rw [show (512 * t + 129) % 512 = 129 by omega]; decide)
  · exact h1 _ hy (by rw [show (512 * t + 130) % 512 = 130 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 131) % 512 = 131 by omega]; decide)
  · exact desc_132 t
  · exact h3 _ hy (by rw [show (512 * t + 133) % 512 = 133 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 134) % 512 = 134 by omega]; decide)
  · exact desc_135 t
  · omega
  · exact h1 _ hy (by rw [show (512 * t + 137) % 512 = 137 by omega]; decide)
  · exact desc_138 t
  · exact h2 _ hy (by rw [show (512 * t + 139) % 512 = 139 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 140) % 512 = 140 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 141) % 512 = 141 by omega]; decide)
  · exact desc_142 t
  · exact h4 _ hy (by rw [show (512 * t + 143) % 512 = 143 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (512 * t + 145) % 512 = 145 by omega]; decide)
  · exact h1 _ hy (by rw [show (512 * t + 146) % 512 = 146 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 147) % 512 = 147 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 148) % 512 = 148 by omega]; decide)
  · exact desc_149 t
  · exact h3 _ hy (by rw [show (512 * t + 150) % 512 = 150 by omega]; decide)
  · exact desc_151 t
  · omega
  · exact h1 _ hy (by rw [show (512 * t + 153) % 512 = 153 by omega]; decide)
  · exact h1 _ hy (by rw [show (512 * t + 154) % 512 = 154 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 155) % 512 = 155 by omega]; decide)
  · exact desc_156 t
  · exact desc_157 t
  · exact h3 _ hy (by rw [show (512 * t + 158) % 512 = 158 by omega]; decide)
  · exact h4 _ hy (by rw [show (512 * t + 159) % 512 = 159 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (512 * t + 161) % 512 = 161 by omega]; decide)
  · exact h1 _ hy (by rw [show (512 * t + 162) % 512 = 162 by omega]; decide)
  · exact desc_163 t
  · exact h2 _ hy (by rw [show (512 * t + 164) % 512 = 164 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 165) % 512 = 165 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 166) % 512 = 166 by omega]; decide)
  · exact h4 _ hy (by rw [show (512 * t + 167) % 512 = 167 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (512 * t + 169) % 512 = 169 by omega]; decide)
  · exact desc_170 t
  · exact h2 _ hy (by rw [show (512 * t + 171) % 512 = 171 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 172) % 512 = 172 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 173) % 512 = 173 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 174) % 512 = 174 by omega]; decide)
  · exact h4 _ hy (by rw [show (512 * t + 175) % 512 = 175 by omega]; decide)
  · omega
  · exact desc_177 t
  · exact h1 _ hy (by rw [show (512 * t + 178) % 512 = 178 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 179) % 512 = 179 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 180) % 512 = 180 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 181) % 512 = 181 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 182) % 512 = 182 by omega]; decide)
  · exact desc_183 t
  · omega
  · exact h1 _ hy (by rw [show (512 * t + 185) % 512 = 185 by omega]; decide)
  · exact h1 _ hy (by rw [show (512 * t + 186) % 512 = 186 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 187) % 512 = 187 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 188) % 512 = 188 by omega]; decide)
  · exact desc_189 t
  · exact h3 _ hy (by rw [show (512 * t + 190) % 512 = 190 by omega]; decide)
  · exact h4 _ hy (by rw [show (512 * t + 191) % 512 = 191 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (512 * t + 193) % 512 = 193 by omega]; decide)
  · exact h1 _ hy (by rw [show (512 * t + 194) % 512 = 194 by omega]; decide)
  · exact desc_195 t
  · exact h2 _ hy (by rw [show (512 * t + 196) % 512 = 196 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 197) % 512 = 197 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 198) % 512 = 198 by omega]; decide)
  · exact desc_199 t
  · omega
  · exact desc_201 t
  · exact h1 _ hy (by rw [show (512 * t + 202) % 512 = 202 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 203) % 512 = 203 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 204) % 512 = 204 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 205) % 512 = 205 by omega]; decide)
  · exact desc_206 t
  · exact h4 _ hy (by rw [show (512 * t + 207) % 512 = 207 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (512 * t + 209) % 512 = 209 by omega]; decide)
  · exact h1 _ hy (by rw [show (512 * t + 210) % 512 = 210 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 211) % 512 = 211 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 212) % 512 = 212 by omega]; decide)
  · exact desc_213 t
  · exact desc_214 t
  · exact h4 _ hy (by rw [show (512 * t + 215) % 512 = 215 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (512 * t + 217) % 512 = 217 by omega]; decide)
  · exact h1 _ hy (by rw [show (512 * t + 218) % 512 = 218 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 219) % 512 = 219 by omega]; decide)
  · exact desc_220 t
  · exact h3 _ hy (by rw [show (512 * t + 221) % 512 = 221 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 222) % 512 = 222 by omega]; decide)
  · exact h4 _ hy (by rw [show (512 * t + 223) % 512 = 223 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (512 * t + 225) % 512 = 225 by omega]; decide)
  · exact h1 _ hy (by rw [show (512 * t + 226) % 512 = 226 by omega]; decide)
  · exact desc_227 t
  · exact h2 _ hy (by rw [show (512 * t + 228) % 512 = 228 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 229) % 512 = 229 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 230) % 512 = 230 by omega]; decide)
  · exact h4 _ hy (by rw [show (512 * t + 231) % 512 = 231 by omega]; decide)
  · omega
  · exact desc_233 t
  · exact desc_234 t
  · exact h2 _ hy (by rw [show (512 * t + 235) % 512 = 235 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 236) % 512 = 236 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 237) % 512 = 237 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 238) % 512 = 238 by omega]; decide)
  · exact h4 _ hy (by rw [show (512 * t + 239) % 512 = 239 by omega]; decide)
  · omega
  · exact desc_241 t
  · exact h1 _ hy (by rw [show (512 * t + 242) % 512 = 242 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 243) % 512 = 243 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 244) % 512 = 244 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 245) % 512 = 245 by omega]; decide)
  · exact desc_246 t
  · exact h4 _ hy (by rw [show (512 * t + 247) % 512 = 247 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (512 * t + 249) % 512 = 249 by omega]; decide)
  · exact h1 _ hy (by rw [show (512 * t + 250) % 512 = 250 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 251) % 512 = 251 by omega]; decide)
  · exact desc_252 t
  · exact h3 _ hy (by rw [show (512 * t + 253) % 512 = 253 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 254) % 512 = 254 by omega]; decide)
  · exact h4 _ hy (by rw [show (512 * t + 255) % 512 = 255 by omega]; decide)

lemma descent_2 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr1 : 256 ≤ r)
    (hr2 : r < 384) (h0 : r % 8 ≠ 0) (hy : 2 ≤ 512 * t + r) :
    ∃ k : ℕ, (f^[k]) (512 * t + r) < 512 * t + r := by
  interval_cases r
  · omega
  · exact h1 _ hy (by rw [show (512 * t + 257) % 512 = 257 by omega]; decide)
  · exact desc_258 t
  · exact h2 _ hy (by rw [show (512 * t + 259) % 512 = 259 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 260) % 512 = 260 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 261) % 512 = 261 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 262) % 512 = 262 by omega]; decide)
  · exact desc_263 t
  · omega
  · exact h1 _ hy (by rw [show (512 * t + 265) % 512 = 265 by omega]; decide)
  · exact h1 _ hy (by rw [show (512 * t + 266) % 512 = 266 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 267) % 512 = 267 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 268) % 512 = 268 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 269) % 512 = 269 by omega]; decide)
  · exact desc_270 t
  · exact desc_271 t
  · omega
  · exact h1 _ hy (by rw [show (512 * t + 273) % 512 = 273 by omega]; decide)
  · exact h1 _ hy (by rw [show (512 * t + 274) % 512 = 274 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 275) % 512 = 275 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 276) % 512 = 276 by omega]; decide)
  · exact desc_277 t
  · exact h3 _ hy (by rw [show (512 * t + 278) % 512 = 278 by omega]; decide)
  · exact h4 _ hy (by rw [show (512 * t + 279) % 512 = 279 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (512 * t + 281) % 512 = 281 by omega]; decide)
  · exact h1 _ hy (by rw [show (512 * t + 282) % 512 = 282 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 283) % 512 = 283 by omega]; decide)
  · exact desc_284 t
  · exact h3 _ hy (by rw [show (512 * t + 285) % 512 = 285 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 286) % 512 = 286 by omega]; decide)
  · exact h4 _ hy (by rw [show (512 * t + 287) % 512 = 287 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (512 * t + 289) % 512 = 289 by omega]; decide)
  · exact desc_290 t
  · exact desc_291 t
  · exact h2 _ hy (by rw [show (512 * t + 292) % 512 = 292 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 293) % 512 = 293 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 294) % 512 = 294 by omega]; decide)
  · exact h4 _ hy (by rw [show (512 * t + 295) % 512 = 295 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (512 * t + 297) % 512 = 297 by omega]; decide)
  · exact desc_298 t
  · exact h2 _ hy (by rw [show (512 * t + 299) % 512 = 299 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 300) % 512 = 300 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 301) % 512 = 301 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 302) % 512 = 302 by omega]; decide)
  · exact desc_303 t
  · omega
  · exact desc_305 t
  · exact h1 _ hy (by rw [show (512 * t + 306) % 512 = 306 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 307) % 512 = 307 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 308) % 512 = 308 by omega]; decide)
  · exact desc_309 t
  · exact h3 _ hy (by rw [show (512 * t + 310) % 512 = 310 by omega]; decide)
  · exact h4 _ hy (by rw [show (512 * t + 311) % 512 = 311 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (512 * t + 313) % 512 = 313 by omega]; decide)
  · exact h1 _ hy (by rw [show (512 * t + 314) % 512 = 314 by omega]; decide)
  · exact desc_315 t
  · exact h2 _ hy (by rw [show (512 * t + 316) % 512 = 316 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 317) % 512 = 317 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 318) % 512 = 318 by omega]; decide)
  · exact h4 _ hy (by rw [show (512 * t + 319) % 512 = 319 by omega]; decide)
  · omega
  · exact desc_321 t
  · exact h1 _ hy (by rw [show (512 * t + 322) % 512 = 322 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 323) % 512 = 323 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 324) % 512 = 324 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 325) % 512 = 325 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 326) % 512 = 326 by omega]; decide)
  · exact desc_327 t
  · omega
  · exact h1 _ hy (by rw [show (512 * t + 329) % 512 = 329 by omega]; decide)
  · exact h1 _ hy (by rw [show (512 * t + 330) % 512 = 330 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 331) % 512 = 331 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 332) % 512 = 332 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 333) % 512 = 333 by omega]; decide)
  · exact desc_334 t
  · exact h4 _ hy (by rw [show (512 * t + 335) % 512 = 335 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (512 * t + 337) % 512 = 337 by omega]; decide)
  · exact h1 _ hy (by rw [show (512 * t + 338) % 512 = 338 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 339) % 512 = 339 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 340) % 512 = 340 by omega]; decide)
  · exact desc_341 t
  · exact h3 _ hy (by rw [show (512 * t + 342) % 512 = 342 by omega]; decide)
  · exact h4 _ hy (by rw [show (512 * t + 343) % 512 = 343 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (512 * t + 345) % 512 = 345 by omega]; decide)
  · exact h1 _ hy (by rw [show (512 * t + 346) % 512 = 346 by omega]; decide)
  · exact desc_347 t
  · exact desc_348 t
  · exact h3 _ hy (by rw [show (512 * t + 349) % 512 = 349 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 350) % 512 = 350 by omega]; decide)
  · exact h4 _ hy (by rw [show (512 * t + 351) % 512 = 351 by omega]; decide)
  · omega
  · exact desc_353 t
  · exact h1 _ hy (by rw [show (512 * t + 354) % 512 = 354 by omega]; decide)
  · exact desc_355 t
  · exact h2 _ hy (by rw [show (512 * t + 356) % 512 = 356 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 357) % 512 = 357 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 358) % 512 = 358 by omega]; decide)
  · exact h4 _ hy (by rw [show (512 * t + 359) % 512 = 359 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (512 * t + 361) % 512 = 361 by omega]; decide)
  · exact desc_362 t
  · exact h2 _ hy (by rw [show (512 * t + 363) % 512 = 363 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 364) % 512 = 364 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 365) % 512 = 365 by omega]; decide)
  · exact desc_366 t
  · exact h4 _ hy (by rw [show (512 * t + 367) % 512 = 367 by omega]; decide)
  · omega
  · exact desc_369 t
  · exact h1 _ hy (by rw [show (512 * t + 370) % 512 = 370 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 371) % 512 = 371 by omega]; decide)
  · exact desc_372 t
  · exact h3 _ hy (by rw [show (512 * t + 373) % 512 = 373 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 374) % 512 = 374 by omega]; decide)
  · exact h4 _ hy (by rw [show (512 * t + 375) % 512 = 375 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (512 * t + 377) % 512 = 377 by omega]; decide)
  · exact desc_378 t
  · exact h2 _ hy (by rw [show (512 * t + 379) % 512 = 379 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 380) % 512 = 380 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 381) % 512 = 381 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 382) % 512 = 382 by omega]; decide)
  · exact h4 _ hy (by rw [show (512 * t + 383) % 512 = 383 by omega]; decide)

lemma descent_3 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr1 : 384 ≤ r)
    (hr2 : r < 512) (h0 : r % 8 ≠ 0) (hy : 2 ≤ 512 * t + r) :
    ∃ k : ℕ, (f^[k]) (512 * t + r) < 512 * t + r := by
  interval_cases r
  · omega
  · exact h1 _ hy (by rw [show (512 * t + 385) % 512 = 385 by omega]; decide)
  · exact h1 _ hy (by rw [show (512 * t + 386) % 512 = 386 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 387) % 512 = 387 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 388) % 512 = 388 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 389) % 512 = 389 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 390) % 512 = 390 by omega]; decide)
  · exact desc_391 t
  · omega
  · exact h1 _ hy (by rw [show (512 * t + 393) % 512 = 393 by omega]; decide)
  · exact h1 _ hy (by rw [show (512 * t + 394) % 512 = 394 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 395) % 512 = 395 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 396) % 512 = 396 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 397) % 512 = 397 by omega]; decide)
  · exact desc_398 t
  · exact h4 _ hy (by rw [show (512 * t + 399) % 512 = 399 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (512 * t + 401) % 512 = 401 by omega]; decide)
  · exact h1 _ hy (by rw [show (512 * t + 402) % 512 = 402 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 403) % 512 = 403 by omega]; decide)
  · exact desc_404 t
  · exact desc_405 t
  · exact h3 _ hy (by rw [show (512 * t + 406) % 512 = 406 by omega]; decide)
  · exact h4 _ hy (by rw [show (512 * t + 407) % 512 = 407 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (512 * t + 409) % 512 = 409 by omega]; decide)
  · exact desc_410 t
  · exact h2 _ hy (by rw [show (512 * t + 411) % 512 = 411 by omega]; decide)
  · exact desc_412 t
  · exact h3 _ hy (by rw [show (512 * t + 413) % 512 = 413 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 414) % 512 = 414 by omega]; decide)
  · exact h4 _ hy (by rw [show (512 * t + 415) % 512 = 415 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (512 * t + 417) % 512 = 417 by omega]; decide)
  · exact h1 _ hy (by rw [show (512 * t + 418) % 512 = 418 by omega]; decide)
  · exact desc_419 t
  · exact h2 _ hy (by rw [show (512 * t + 420) % 512 = 420 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 421) % 512 = 421 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 422) % 512 = 422 by omega]; decide)
  · exact desc_423 t
  · omega
  · exact h1 _ hy (by rw [show (512 * t + 425) % 512 = 425 by omega]; decide)
  · exact desc_426 t
  · exact h2 _ hy (by rw [show (512 * t + 427) % 512 = 427 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 428) % 512 = 428 by omega]; decide)
  · exact desc_429 t
  · exact h3 _ hy (by rw [show (512 * t + 430) % 512 = 430 by omega]; decide)
  · exact h4 _ hy (by rw [show (512 * t + 431) % 512 = 431 by omega]; decide)
  · omega
  · exact desc_433 t
  · exact h1 _ hy (by rw [show (512 * t + 434) % 512 = 434 by omega]; decide)
  · exact desc_435 t
  · exact h2 _ hy (by rw [show (512 * t + 436) % 512 = 436 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 437) % 512 = 437 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 438) % 512 = 438 by omega]; decide)
  · exact h4 _ hy (by rw [show (512 * t + 439) % 512 = 439 by omega]; decide)
  · omega
  · exact desc_441 t
  · exact h1 _ hy (by rw [show (512 * t + 442) % 512 = 442 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 443) % 512 = 443 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 444) % 512 = 444 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 445) % 512 = 445 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 446) % 512 = 446 by omega]; decide)
  · exact h4 _ hy (by rw [show (512 * t + 447) % 512 = 447 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (512 * t + 449) % 512 = 449 by omega]; decide)
  · exact h1 _ hy (by rw [show (512 * t + 450) % 512 = 450 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 451) % 512 = 451 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 452) % 512 = 452 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 453) % 512 = 453 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 454) % 512 = 454 by omega]; decide)
  · exact desc_455 t
  · omega
  · exact h1 _ hy (by rw [show (512 * t + 457) % 512 = 457 by omega]; decide)
  · exact h1 _ hy (by rw [show (512 * t + 458) % 512 = 458 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 459) % 512 = 459 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 460) % 512 = 460 by omega]; decide)
  · exact desc_461 t
  · exact desc_462 t
  · exact h4 _ hy (by rw [show (512 * t + 463) % 512 = 463 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (512 * t + 465) % 512 = 465 by omega]; decide)
  · exact h1 _ hy (by rw [show (512 * t + 466) % 512 = 466 by omega]; decide)
  · exact desc_467 t
  · exact h2 _ hy (by rw [show (512 * t + 468) % 512 = 468 by omega]; decide)
  · exact desc_469 t
  · exact h3 _ hy (by rw [show (512 * t + 470) % 512 = 470 by omega]; decide)
  · exact h4 _ hy (by rw [show (512 * t + 471) % 512 = 471 by omega]; decide)
  · omega
  · exact desc_473 t
  · exact h1 _ hy (by rw [show (512 * t + 474) % 512 = 474 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 475) % 512 = 475 by omega]; decide)
  · exact desc_476 t
  · exact h3 _ hy (by rw [show (512 * t + 477) % 512 = 477 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 478) % 512 = 478 by omega]; decide)
  · exact h4 _ hy (by rw [show (512 * t + 479) % 512 = 479 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (512 * t + 481) % 512 = 481 by omega]; decide)
  · exact h1 _ hy (by rw [show (512 * t + 482) % 512 = 482 by omega]; decide)
  · exact desc_483 t
  · exact h2 _ hy (by rw [show (512 * t + 484) % 512 = 484 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 485) % 512 = 485 by omega]; decide)
  · exact desc_486 t
  · exact h4 _ hy (by rw [show (512 * t + 487) % 512 = 487 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (512 * t + 489) % 512 = 489 by omega]; decide)
  · exact desc_490 t
  · exact h2 _ hy (by rw [show (512 * t + 491) % 512 = 491 by omega]; decide)
  · exact desc_492 t
  · exact h3 _ hy (by rw [show (512 * t + 493) % 512 = 493 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 494) % 512 = 494 by omega]; decide)
  · exact h4 _ hy (by rw [show (512 * t + 495) % 512 = 495 by omega]; decide)
  · omega
  · exact desc_497 t
  · exact desc_498 t
  · exact h2 _ hy (by rw [show (512 * t + 499) % 512 = 499 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 500) % 512 = 500 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 501) % 512 = 501 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 502) % 512 = 502 by omega]; decide)
  · exact h4 _ hy (by rw [show (512 * t + 503) % 512 = 503 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (512 * t + 505) % 512 = 505 by omega]; decide)
  · exact h1 _ hy (by rw [show (512 * t + 506) % 512 = 506 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 507) % 512 = 507 by omega]; decide)
  · exact h2 _ hy (by rw [show (512 * t + 508) % 512 = 508 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 509) % 512 = 509 by omega]; decide)
  · exact h3 _ hy (by rw [show (512 * t + 510) % 512 = 510 by omega]; decide)
  · exact h4 _ hy (by rw [show (512 * t + 511) % 512 = 511 by omega]; decide)

lemma descent (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (y : ℕ) (hy : 2 ≤ y) :
    ∃ k : ℕ, (f^[k]) y < y := by
  by_cases h0 : y % 8 = 0
  · exact desc_zero y h0 (by omega)
  obtain ⟨t, r, hr, rfl⟩ : ∃ t r, r < 512 ∧ y = 512 * t + r :=
    ⟨y / 512, y % 512, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod y 512).symm⟩
  have h0' : r % 8 ≠ 0 := by omega
  rcases Nat.lt_or_ge r 128 with hlt0 | hge0
  · exact descent_0 h1 h2 h3 h4 t r (by omega) hlt0 h0' hy
  rcases Nat.lt_or_ge r 256 with hlt1 | hge1
  · exact descent_1 h1 h2 h3 h4 t r (by omega) hlt1 h0' hy
  rcases Nat.lt_or_ge r 384 with hlt2 | hge2
  · exact descent_2 h1 h2 h3 h4 t r (by omega) hlt2 h0' hy
  exact descent_3 h1 h2 h3 h4 t r (by omega) hr h0' hy

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a329263.main := by
  intro h1 h2 h3 h4
  have key : ∀ y : ℕ, 1 ≤ y → ∃ j, (f^[j]) y = 1 := by
    intro y
    induction y using Nat.strong_induction_on with
    | _ y ih =>
      intro hy
      rcases Nat.lt_or_ge y 2 with hl | hl
      · exact ⟨0, by simp only [Function.iterate_zero, id]; omega⟩
      · obtain ⟨k, hk⟩ := descent h1 h2 h3 h4 y hl
        obtain ⟨j, hj⟩ := ih _ hk (iter_pos k y hy)
        exact ⟨j + k, by rw [Function.iterate_add_apply, hj]⟩
  exact key

end OMA.R_oeis_a329263_R1

