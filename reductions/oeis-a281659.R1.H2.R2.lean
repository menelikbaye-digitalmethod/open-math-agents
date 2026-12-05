import OMAReductions.R_oeis_a281659_R1

/-!
# Squarefree descent for the odd part of A281659

Both quadratic forms are homogeneous. Representations therefore scale by
squares. The remaining cases are the squarefree kernels, together with the
two exceptional square classes whose primitive representatives are absent.
For those classes it suffices to treat odd prime square multipliers.
The seeds for every odd prime up to 211 are proved below, leaving only larger primes.
-/

namespace OMA.R_oeis_a281659_R1_H2_R2

open OMA.S_oeis_a281659

def H1 : Prop :=
  ∀ n : ℕ, Odd n → Squarefree n → n ≠ 71 → n ≠ 85 → ∃ x y z w : ℕ, P n x y z w

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → 211 < p → ∃ x y z w : ℕ, P (71 * p ^ 2) x y z w

def H3 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → 211 < p → ∃ x y z w : ℕ, P (85 * p ^ 2) x y z w

lemma scale_representation (n k x y z w : ℕ) (h : P n x y z w) :
    P (k ^ 2 * n) (k * x) (k * y) (k * z) (k * w) := by
  rcases h with ⟨⟨r, hr⟩, hn⟩
  constructor
  · refine ⟨k * r, ?_⟩
    calc
      9 * (k * x) ^ 2 + 16 * (k * y) ^ 2 + 24 * (k * z) ^ 2 + 48 * (k * w) ^ 2 =
          k ^ 2 * (9 * x ^ 2 + 16 * y ^ 2 + 24 * z ^ 2 + 48 * w ^ 2) := by ring
      _ = k ^ 2 * (r * r) := by rw [hr]
      _ = (k * r) * (k * r) := by ring
  · calc
      (k * x) ^ 2 + (k * y) ^ 2 + (k * z) ^ 2 + (k * w) ^ 2 =
          k ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) := by ring
      _ = k ^ 2 * n := by rw [hn]

lemma lift_from_prime_square (b k : ℕ) (hk : Odd k) (hkl : 1 < k)
    (h : ∀ p : ℕ, p.Prime → Odd p → ∃ x y z w : ℕ, P (b * p ^ 2) x y z w) :
    ∃ x y z w : ℕ, P (b * k ^ 2) x y z w := by
  obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
  obtain ⟨q, hq⟩ := hpk
  have hpo : Odd p := (Nat.odd_mul.mp (show Odd (p * q) by simpa only [← hq] using hk)).1
  obtain ⟨x, y, z, w, hP⟩ := h p hp hpo
  refine ⟨q * x, q * y, q * z, q * w, ?_⟩
  have heq : q ^ 2 * (b * p ^ 2) = b * k ^ 2 := by rw [hq]; ring
  simpa only [heq] using scale_representation (b * p ^ 2) q x y z w hP

lemma seed_71_3 : P (71 * 3 ^ 2) 17 1 5 18 := by
  refine ⟨⟨137, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_5 : P (71 * 5 ^ 2) 27 31 2 9 := by
  refine ⟨⟨161, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_7 : P (71 * 7 ^ 2) 3 38 1 45 := by
  refine ⟨⟨347, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_11 : P (71 * 11 ^ 2) 75 22 9 49 := by
  refine ⟨⟨419, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_13 : P (71 * 13 ^ 2) 105 21 2 23 := by
  refine ⟨⟨363, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_17 : P (71 * 17 ^ 2) 15 39 2 137 := by
  refine ⟨⟨963, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_19 : P (71 * 19 ^ 2) 45 103 1 114 := by
  refine ⟨⟨901, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_23 : P (71 * 23 ^ 2) 45 153 5 110 := by
  refine ⟨⟨987, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_29 : P (71 * 29 ^ 2) 117 214 1 15 := by
  refine ⟨⟨931, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_31 : P (71 * 31 ^ 2) 21 246 7 85 := by
  refine ⟨⟨1149, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_37 : P (71 * 37 ^ 2) 267 122 1 105 := by
  refine ⟨⟨1187, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_41 : P (71 * 41 ^ 2) 103 209 6 255 := by
  refine ⟨⟨1979, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_43 : P (71 * 43 ^ 2) 345 43 1 102 := by
  refine ⟨⟨1265, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_47 : P (71 * 47 ^ 2) 33 150 5 365 := by
  refine ⟨⟨2601, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_53 : P (71 * 53 ^ 2) 291 293 3 170 := by
  refine ⟨⟨1877, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_59 : P (71 * 59 ^ 2) 15 381 2 319 := by
  refine ⟨⟨2685, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_61 : P (71 * 61 ^ 2) 465 187 1 114 := by
  refine ⟨⟨1769, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_67 : P (71 * 67 ^ 2) 399 142 15 373 := by
  refine ⟨⟨2905, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_71 : P (71 * 71 ^ 2) 597 9 14 35 := by
  refine ⟨⟨1809, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_73 : P (71 * 73 ^ 2) 563 190 3 159 := by
  refine ⟨⟨2155, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_79 : P (71 * 79 ^ 2) 495 438 1 79 := by
  refine ⟨⟨2361, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_83 : P (71 * 83 ^ 2) 465 514 7 93 := by
  refine ⟨⟨2567, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_89 : P (71 * 89 ^ 2) 501 558 5 1 := by
  refine ⟨⟨2691, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_97 : P (71 * 97 ^ 2) 381 562 3 455 := by
  refine ⟨⟨4037, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_101 : P (71 * 101 ^ 2) 335 782 9 21 := by
  refine ⟨⟨3289, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_103 : P (71 * 103 ^ 2) 303 802 1 135 := by
  refine ⟨⟨3463, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_107 : P (71 * 107 ^ 2) 27 710 5 555 := by
  refine ⟨⟨4781, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_109 : P (71 * 109 ^ 2) 555 701 5 210 := by
  refine ⟨⟨3571, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_113 : P (71 * 113 ^ 2) 97 905 18 279 := by
  refine ⟨⟨4115, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_127 : P (71 * 127 ^ 2) 147 1050 5 145 := by
  refine ⟨⟨4341, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_131 : P (71 * 131 ^ 2) 141 371 3 1030 := by
  refine ⟨⟨7301, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_137 : P (71 * 137 ^ 2) 1119 283 5 18 := by
  refine ⟨⟨3545, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_139 : P (71 * 139 ^ 2) 1125 258 1 199 := by
  refine ⟨⟨3789, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_149 : P (71 * 149 ^ 2) 399 994 3 655 := by
  refine ⟨⟨6151, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_151 : P (71 * 151 ^ 2) 351 1179 2 325 := by
  refine ⟨⟨5331, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_157 : P (71 * 157 ^ 2) 1197 537 1 170 := by
  refine ⟨⟨4347, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_163 : P (71 * 163 ^ 2) 513 598 1 1125 := by
  refine ⟨⟨8297, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_167 : P (71 * 167 ^ 2) 1161 13 2 795 := by
  refine ⟨⟨6517, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_173 : P (71 * 173 ^ 2) 117 1166 5 867 := by
  refine ⟨⟨7613, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_179 : P (71 * 179 ^ 2) 1387 94 9 585 := by
  refine ⟨⟨5821, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_181 : P (71 * 181 ^ 2) 1401 590 1 123 := by
  refine ⟨⟨4895, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_191 : P (71 * 191 ^ 2) 525 193 14 1509 := by
  refine ⟨⟨10601, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_193 : P (71 * 193 ^ 2) 1569 417 2 95 := by
  refine ⟨⟨5037, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_197 : P (71 * 197 ^ 2) 233 1355 15 930 := by
  refine ⟨⟨8449, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_199 : P (71 * 199 ^ 2) 1641 253 5 234 := by
  refine ⟨⟨5281, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_211 : P (71 * 211 ^ 2) 1125 694 3 1189 := by
  refine ⟨⟨9325, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_3 : P (85 * 3 ^ 2) 24 13 4 2 := by
  refine ⟨⟨92, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_5 : P (85 * 5 ^ 2) 40 5 4 22 := by
  refine ⟨⟨196, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_7 : P (85 * 7 ^ 2) 32 56 2 1 := by
  refine ⟨⟨244, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_11 : P (85 * 11 ^ 2) 43 80 10 44 := by
  refine ⟨⟨463, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_13 : P (85 * 13 ^ 2) 43 100 4 50 := by
  refine ⟨⟨545, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_17 : P (85 * 17 ^ 2) 128 76 2 49 := by
  refine ⟨⟨596, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_19 : P (85 * 19 ^ 2) 172 26 8 19 := by
  refine ⟨⟨544, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_23 : P (85 * 23 ^ 2) 36 190 0 87 := by
  refine ⟨⟨976, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_29 : P (85 * 29 ^ 2) 264 5 0 42 := by
  refine ⟨⟨844, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_31 : P (85 * 31 ^ 2) 67 274 2 46 := by
  refine ⟨⟨1159, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_37 : P (85 * 37 ^ 2) 5 320 4 118 := by
  refine ⟨⟨1519, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_41 : P (85 * 41 ^ 2) 121 8 4 358 := by
  refine ⟨⟨2507, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_43 : P (85 * 43 ^ 2) 335 50 2 206 := by
  refine ⟨⟨1757, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_47 : P (85 * 47 ^ 2) 348 95 6 240 := by
  refine ⟨⟨2000, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_53 : P (85 * 53 ^ 2) 337 346 2 74 := by
  refine ⟨⟨1789, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_59 : P (85 * 59 ^ 2) 272 416 2 221 := by
  refine ⟨⟨2404, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_61 : P (85 * 61 ^ 2) 360 355 12 246 := by
  refine ⟨⟨2468, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_67 : P (85 * 67 ^ 2) 232 515 4 250 := by
  refine ⟨⟨2780, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_71 : P (85 * 71 ^ 2) 220 455 2 416 := by
  refine ⟨⟨3472, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_73 : P (85 * 73 ^ 2) 529 412 4 58 := by
  refine ⟨⟨2323, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_79 : P (85 * 79 ^ 2) 316 655 2 40 := by
  refine ⟨⟨2800, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_83 : P (85 * 83 ^ 2) 661 212 4 322 := by
  refine ⟨⟨3103, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_89 : P (85 * 89 ^ 2) 17 614 8 544 := by
  refine ⟨⟨4499, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_97 : P (85 * 97 ^ 2) 727 460 10 244 := by
  refine ⟨⟨3317, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_101 : P (85 * 101 ^ 2) 245 380 8 814 := by
  refine ⟨⟨5887, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_103 : P (85 * 103 ^ 2) 472 575 16 590 := by
  refine ⟨⟨4900, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_107 : P (85 * 107 ^ 2) 637 740 14 140 := by
  refine ⟨⟨3655, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_109 : P (85 * 109 ^ 2) 80 1000 2 59 := by
  refine ⟨⟨4028, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_113 : P (85 * 113 ^ 2) 944 432 6 87 := by
  refine ⟨⟨3372, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_127 : P (85 * 127 ^ 2) 143 1160 4 70 := by
  refine ⟨⟨4685, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_131 : P (85 * 131 ^ 2) 340 1115 2 316 := by
  refine ⟨⟨5072, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_137 : P (85 * 137 ^ 2) 1148 90 0 519 := by
  refine ⟨⟨4992, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_139 : P (85 * 139 ^ 2) 1192 461 8 94 := by
  refine ⟨⟨4076, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_149 : P (85 * 149 ^ 2) 1216 620 2 155 := by
  refine ⟨⟨4540, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_151 : P (85 * 151 ^ 2) 1121 812 14 148 := by
  refine ⟨⟨4787, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_157 : P (85 * 157 ^ 2) 1228 251 2 724 := by
  refine ⟨⟨6304, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_163 : P (85 * 163 ^ 2) 352 1376 2 491 := by
  refine ⟨⟨6556, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_167 : P (85 * 167 ^ 2) 1031 1072 4 398 := by
  refine ⟨⟨5963, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_173 : P (85 * 173 ^ 2) 1108 845 10 776 := by
  refine ⟨⟨7168, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_179 : P (85 * 179 ^ 2) 1388 450 0 771 := by
  refine ⟨⟨7008, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_181 : P (85 * 181 ^ 2) 187 450 0 1596 := by
  refine ⟨⟨11217, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_191 : P (85 * 191 ^ 2) 947 934 2 1154 := by
  refine ⟨⟨9271, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_193 : P (85 * 193 ^ 2) 1668 530 0 321 := by
  refine ⟨⟨5872, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_197 : P (85 * 197 ^ 2) 1608 835 0 126 := by
  refine ⟨⟨5932, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_199 : P (85 * 199 ^ 2) 1604 535 10 712 := by
  refine ⟨⟨7216, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_211 : P (85 * 211 ^ 2) 1492 866 8 899 := by
  refine ⟨⟨8416, ?_⟩, ?_⟩ <;> norm_num

lemma small_odd_prime_cases (p : ℕ) (hp : p.Prime) (ho : Odd p) (hbound : p ≤ 211) :
    p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 ∨ p = 37 ∨ p = 41 ∨ p = 43 ∨ p = 47 ∨ p = 53 ∨ p = 59 ∨ p = 61 ∨ p = 67 ∨ p = 71 ∨ p = 73 ∨ p = 79 ∨ p = 83 ∨ p = 89 ∨ p = 97 ∨ p = 101 ∨ p = 103 ∨ p = 107 ∨ p = 109 ∨ p = 113 ∨ p = 127 ∨ p = 131 ∨ p = 137 ∨ p = 139 ∨ p = 149 ∨ p = 151 ∨ p = 157 ∨ p = 163 ∨ p = 167 ∨ p = 173 ∨ p = 179 ∨ p = 181 ∨ p = 191 ∨ p = 193 ∨ p = 197 ∨ p = 199 ∨ p = 211 := by
  have hp2 := hp.two_le
  interval_cases p <;> norm_num at *

lemma small_prime_seeds_71 (p : ℕ) (hp : p.Prime) (ho : Odd p) (hbound : p ≤ 211) :
    ∃ x y z w : ℕ, P (71 * p ^ 2) x y z w := by
  rcases small_odd_prime_cases p hp ho hbound with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨17, 1, 5, 18, seed_71_3⟩
  · exact ⟨27, 31, 2, 9, seed_71_5⟩
  · exact ⟨3, 38, 1, 45, seed_71_7⟩
  · exact ⟨75, 22, 9, 49, seed_71_11⟩
  · exact ⟨105, 21, 2, 23, seed_71_13⟩
  · exact ⟨15, 39, 2, 137, seed_71_17⟩
  · exact ⟨45, 103, 1, 114, seed_71_19⟩
  · exact ⟨45, 153, 5, 110, seed_71_23⟩
  · exact ⟨117, 214, 1, 15, seed_71_29⟩
  · exact ⟨21, 246, 7, 85, seed_71_31⟩
  · exact ⟨267, 122, 1, 105, seed_71_37⟩
  · exact ⟨103, 209, 6, 255, seed_71_41⟩
  · exact ⟨345, 43, 1, 102, seed_71_43⟩
  · exact ⟨33, 150, 5, 365, seed_71_47⟩
  · exact ⟨291, 293, 3, 170, seed_71_53⟩
  · exact ⟨15, 381, 2, 319, seed_71_59⟩
  · exact ⟨465, 187, 1, 114, seed_71_61⟩
  · exact ⟨399, 142, 15, 373, seed_71_67⟩
  · exact ⟨597, 9, 14, 35, seed_71_71⟩
  · exact ⟨563, 190, 3, 159, seed_71_73⟩
  · exact ⟨495, 438, 1, 79, seed_71_79⟩
  · exact ⟨465, 514, 7, 93, seed_71_83⟩
  · exact ⟨501, 558, 5, 1, seed_71_89⟩
  · exact ⟨381, 562, 3, 455, seed_71_97⟩
  · exact ⟨335, 782, 9, 21, seed_71_101⟩
  · exact ⟨303, 802, 1, 135, seed_71_103⟩
  · exact ⟨27, 710, 5, 555, seed_71_107⟩
  · exact ⟨555, 701, 5, 210, seed_71_109⟩
  · exact ⟨97, 905, 18, 279, seed_71_113⟩
  · exact ⟨147, 1050, 5, 145, seed_71_127⟩
  · exact ⟨141, 371, 3, 1030, seed_71_131⟩
  · exact ⟨1119, 283, 5, 18, seed_71_137⟩
  · exact ⟨1125, 258, 1, 199, seed_71_139⟩
  · exact ⟨399, 994, 3, 655, seed_71_149⟩
  · exact ⟨351, 1179, 2, 325, seed_71_151⟩
  · exact ⟨1197, 537, 1, 170, seed_71_157⟩
  · exact ⟨513, 598, 1, 1125, seed_71_163⟩
  · exact ⟨1161, 13, 2, 795, seed_71_167⟩
  · exact ⟨117, 1166, 5, 867, seed_71_173⟩
  · exact ⟨1387, 94, 9, 585, seed_71_179⟩
  · exact ⟨1401, 590, 1, 123, seed_71_181⟩
  · exact ⟨525, 193, 14, 1509, seed_71_191⟩
  · exact ⟨1569, 417, 2, 95, seed_71_193⟩
  · exact ⟨233, 1355, 15, 930, seed_71_197⟩
  · exact ⟨1641, 253, 5, 234, seed_71_199⟩
  · exact ⟨1125, 694, 3, 1189, seed_71_211⟩

lemma small_prime_seeds_85 (p : ℕ) (hp : p.Prime) (ho : Odd p) (hbound : p ≤ 211) :
    ∃ x y z w : ℕ, P (85 * p ^ 2) x y z w := by
  rcases small_odd_prime_cases p hp ho hbound with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨24, 13, 4, 2, seed_85_3⟩
  · exact ⟨40, 5, 4, 22, seed_85_5⟩
  · exact ⟨32, 56, 2, 1, seed_85_7⟩
  · exact ⟨43, 80, 10, 44, seed_85_11⟩
  · exact ⟨43, 100, 4, 50, seed_85_13⟩
  · exact ⟨128, 76, 2, 49, seed_85_17⟩
  · exact ⟨172, 26, 8, 19, seed_85_19⟩
  · exact ⟨36, 190, 0, 87, seed_85_23⟩
  · exact ⟨264, 5, 0, 42, seed_85_29⟩
  · exact ⟨67, 274, 2, 46, seed_85_31⟩
  · exact ⟨5, 320, 4, 118, seed_85_37⟩
  · exact ⟨121, 8, 4, 358, seed_85_41⟩
  · exact ⟨335, 50, 2, 206, seed_85_43⟩
  · exact ⟨348, 95, 6, 240, seed_85_47⟩
  · exact ⟨337, 346, 2, 74, seed_85_53⟩
  · exact ⟨272, 416, 2, 221, seed_85_59⟩
  · exact ⟨360, 355, 12, 246, seed_85_61⟩
  · exact ⟨232, 515, 4, 250, seed_85_67⟩
  · exact ⟨220, 455, 2, 416, seed_85_71⟩
  · exact ⟨529, 412, 4, 58, seed_85_73⟩
  · exact ⟨316, 655, 2, 40, seed_85_79⟩
  · exact ⟨661, 212, 4, 322, seed_85_83⟩
  · exact ⟨17, 614, 8, 544, seed_85_89⟩
  · exact ⟨727, 460, 10, 244, seed_85_97⟩
  · exact ⟨245, 380, 8, 814, seed_85_101⟩
  · exact ⟨472, 575, 16, 590, seed_85_103⟩
  · exact ⟨637, 740, 14, 140, seed_85_107⟩
  · exact ⟨80, 1000, 2, 59, seed_85_109⟩
  · exact ⟨944, 432, 6, 87, seed_85_113⟩
  · exact ⟨143, 1160, 4, 70, seed_85_127⟩
  · exact ⟨340, 1115, 2, 316, seed_85_131⟩
  · exact ⟨1148, 90, 0, 519, seed_85_137⟩
  · exact ⟨1192, 461, 8, 94, seed_85_139⟩
  · exact ⟨1216, 620, 2, 155, seed_85_149⟩
  · exact ⟨1121, 812, 14, 148, seed_85_151⟩
  · exact ⟨1228, 251, 2, 724, seed_85_157⟩
  · exact ⟨352, 1376, 2, 491, seed_85_163⟩
  · exact ⟨1031, 1072, 4, 398, seed_85_167⟩
  · exact ⟨1108, 845, 10, 776, seed_85_173⟩
  · exact ⟨1388, 450, 0, 771, seed_85_179⟩
  · exact ⟨187, 450, 0, 1596, seed_85_181⟩
  · exact ⟨947, 934, 2, 1154, seed_85_191⟩
  · exact ⟨1668, 530, 0, 321, seed_85_193⟩
  · exact ⟨1608, 835, 0, 126, seed_85_197⟩
  · exact ⟨1604, 535, 10, 712, seed_85_199⟩
  · exact ⟨1492, 866, 8, 899, seed_85_211⟩

/- Explicit odd nonsquare families and unbounded squarefree classes. -/
lemma quartic_representation (t : ℕ) :
    P (16 * (t + 1) ^ 4 + (t + 1) ^ 2 + 1)
      (4 * t ^ 2 + 8 * t + 3) (3 * t + 3) 0 0 := by
  refine ⟨⟨3 * (4 * (t + 1) ^ 2 + 1), ?_⟩, ?_⟩ <;> ring

lemma quartic_nonsquare (t : ℕ) :
    ¬ IsSquare (16 * (t + 1) ^ 4 + (t + 1) ^ 2 + 1) := by
  rintro ⟨r, hr⟩
  have hlo : (4 * (t + 1) ^ 2) ^ 2 < 16 * (t + 1) ^ 4 + (t + 1) ^ 2 + 1 := by
    nlinarith [sq_nonneg (t : ℤ)]
  have hhi : 16 * (t + 1) ^ 4 + (t + 1) ^ 2 + 1 < (4 * (t + 1) ^ 2 + 1) ^ 2 := by
    calc
      _ < (16 * (t + 1) ^ 4 + (t + 1) ^ 2 + 1) + 7 * (t + 1) ^ 2 := by
        have hpos : 0 < 7 * (t + 1) ^ 2 := by positivity
        omega
      _ = _ := by ring
  have hcases : r ≤ 4 * (t + 1) ^ 2 ∨ 4 * (t + 1) ^ 2 + 1 ≤ r := by omega
  rcases hcases with h | h <;> nlinarith

lemma quartic_odd (u : ℕ) : Odd (16 * ((2 * u + 1) + 1) ^ 4 + ((2 * u + 1) + 1) ^ 2 + 1) := by
  refine ⟨8 * (2 * u + 2) ^ 4 + 2 * (u + 1) ^ 2, ?_⟩
  ring

theorem infinitely_many_odd_nonsquare :
    Set.Infinite {n : ℕ | Odd n ∧ ¬ IsSquare n ∧ 0 < a n} := by
  let f : ℕ → ℕ := fun u => 16 * ((2 * u + 1) + 1) ^ 4 + ((2 * u + 1) + 1) ^ 2 + 1
  have hm : StrictMono f := by
    intro u v huv
    dsimp [f]
    gcongr
  have hi : Set.Infinite (Set.range f) := Set.infinite_range_of_injective hm.injective
  apply hi.mono
  rintro n ⟨u, rfl⟩
  refine ⟨quartic_odd u, quartic_nonsquare (2 * u + 1), ?_⟩
  apply (OMA.R_oeis_a281659_R1.pos_iff _).mpr
  exact ⟨_, _, 0, 0, quartic_representation (2 * u + 1)⟩


lemma quartic_coprime_parameter (m : ℕ) :
    Nat.Coprime (16 * (2 * m) ^ 4 + (2 * m) ^ 2 + 1) m := by
  have heq : 16 * (2 * m) ^ 4 + (2 * m) ^ 2 + 1 = 1 + m * (256 * m ^ 3 + 4 * m) := by
    ring
  rw [heq, Nat.coprime_add_mul_left_left]
  simp

lemma quartic_coprime_family (m : ℕ) (hm : 0 < m) :
    Odd (16 * (2 * m) ^ 4 + (2 * m) ^ 2 + 1) ∧
    ¬ IsSquare (16 * (2 * m) ^ 4 + (2 * m) ^ 2 + 1) ∧
    0 < a (16 * (2 * m) ^ 4 + (2 * m) ^ 2 + 1) ∧
    Nat.Coprime (16 * (2 * m) ^ 4 + (2 * m) ^ 2 + 1) m := by
  have ht : (2 * m - 1) + 1 = 2 * m := Nat.sub_add_cancel (by omega)
  refine ⟨?_, ?_, ?_, quartic_coprime_parameter m⟩
  · refine ⟨8 * (2 * m) ^ 4 + 2 * m ^ 2, ?_⟩
    ring
  · simpa only [ht] using quartic_nonsquare (2 * m - 1)
  · apply (OMA.R_oeis_a281659_R1.pos_iff _).mpr
    refine ⟨4 * (2 * m - 1) ^ 2 + 8 * (2 * m - 1) + 3, 3 * (2 * m - 1) + 3, 0, 0, ?_⟩
    simpa only [ht] using quartic_representation (2 * m - 1)

theorem unbounded_squarefree_classes (B : ℕ) :
    ∃ b k x y z w : ℕ, B < b ∧ Squarefree b ∧ Odd b ∧ b ≠ 1 ∧
      P (k ^ 2 * b) x y z w := by
  let m := B.factorial
  let n := 16 * (2 * m) ^ 4 + (2 * m) ^ 2 + 1
  obtain ⟨hnodd, hnns, hnpos, hcop⟩ := quartic_coprime_family m (Nat.factorial_pos B)
  obtain ⟨x, y, z, w, hP⟩ := (OMA.R_oeis_a281659_R1.pos_iff _).mp hnpos
  obtain ⟨b, k, hkb, hfree⟩ := Nat.sq_mul_squarefree n
  have hbodd : Odd b := (Nat.odd_mul.mp (show Odd (k ^ 2 * b) by
    simpa only [hkb] using hnodd)).2
  have hb1 : b ≠ 1 := by
    intro hb
    apply hnns
    change IsSquare n
    refine ⟨k, ?_⟩
    simpa only [hb, mul_one, pow_two] using hkb.symm
  have hbpos : 0 < b := by
    obtain ⟨t, ht⟩ := hbodd
    omega
  have hbdiv : b ∣ n := by
    rw [← hkb]
    exact dvd_mul_left _ _
  have hbco : Nat.Coprime b m := Nat.Coprime.of_dvd_left hbdiv hcop
  have hbound : B < b := by
    by_contra h
    have hbB : b ≤ B := by omega
    exact hb1 (hbco.eq_one_of_dvd (Nat.dvd_factorial hbpos hbB))
  refine ⟨b, k, x, y, z, w, hbound, hfree, hbodd, hb1, ?_⟩
  simpa only [hkb] using hP

theorem main : H1 → H2 → H3 → OMA.R_oeis_a281659_R1.H2 := by
  intro hfree h71 h85 n hn _ hn71 hn85
  have all71 : ∀ p : ℕ, p.Prime → Odd p → ∃ x y z w : ℕ, P (71 * p ^ 2) x y z w := by
    intro p hp ho
    by_cases hsmall : p ≤ 211
    · exact small_prime_seeds_71 p hp ho hsmall
    · exact h71 p hp ho (by omega)
  have all85 : ∀ p : ℕ, p.Prime → Odd p → ∃ x y z w : ℕ, P (85 * p ^ 2) x y z w := by
    intro p hp ho
    by_cases hsmall : p ≤ 211
    · exact small_prime_seeds_85 p hp ho hsmall
    · exact h85 p hp ho (by omega)
  obtain ⟨a, k, hka, hfreea⟩ := Nat.sq_mul_squarefree n
  have hodd : Odd (k ^ 2 * a) := by simpa only [hka] using hn
  have ha : Odd a := (Nat.odd_mul.mp hodd).2
  have hk : Odd k := by
    simpa [pow_two, Nat.odd_mul] using (Nat.odd_mul.mp hodd).1
  by_cases ha71 : a = 71
  · subst a
    have hk1 : k ≠ 1 := by
      intro h
      apply hn71
      simpa [h] using hka.symm
    have hkl : 1 < k := by
      obtain ⟨t, ht⟩ := hk
      omega
    rw [← hka]
    simpa only [Nat.mul_comm] using lift_from_prime_square 71 k hk hkl all71
  · by_cases ha85 : a = 85
    · subst a
      have hk1 : k ≠ 1 := by
        intro h
        apply hn85
        simpa [h] using hka.symm
      have hkl : 1 < k := by
        obtain ⟨t, ht⟩ := hk
        omega
      rw [← hka]
      simpa only [Nat.mul_comm] using lift_from_prime_square 85 k hk hkl all85
    · obtain ⟨x, y, z, w, hP⟩ := hfree a ha hfreea ha71 ha85
      refine ⟨k * x, k * y, k * z, k * w, ?_⟩
      simpa only [hka] using scale_representation a k x y z w hP

namespace ThreeModFour

lemma representation (s : ℕ) :
    P (s ^ 4 + s ^ 2 + 1) (s ^ 2) 1 s 0 := by
  refine ⟨⟨3 * s ^ 2 + 4, ?_⟩, ?_⟩ <;> ring

lemma nonsquare (s : ℕ) (hs : 0 < s) : ¬ IsSquare (s ^ 4 + s ^ 2 + 1) := by
  have hlo : (s ^ 2) ^ 2 < s ^ 4 + s ^ 2 + 1 := by
    calc
      _ = s ^ 4 := by ring
      _ < _ := by omega
  have hhi : s ^ 4 + s ^ 2 + 1 < (s ^ 2 + 1) ^ 2 := by
    calc
      _ < (s ^ 4 + s ^ 2 + 1) + s ^ 2 := by
        have hpos : 0 < s ^ 2 := by positivity
        omega
      _ = _ := by ring
  rintro ⟨r, hr⟩
  by_cases h : r ≤ s ^ 2
  · have hb : r * r ≤ (s ^ 2) ^ 2 := by
      simpa only [pow_two] using Nat.mul_self_le_mul_self h
    omega
  · have h' : s ^ 2 + 1 ≤ r := by omega
    have hb : (s ^ 2 + 1) ^ 2 ≤ r * r := by
      simpa only [pow_two] using Nat.mul_self_le_mul_self h'
    omega

lemma residue (u : ℕ) : ((2 * u + 1) ^ 4 + (2 * u + 1) ^ 2 + 1) % 4 = 3 := by
  have heq : (2 * u + 1) ^ 4 + (2 * u + 1) ^ 2 + 1 =
      4 * (4 * u ^ 4 + 8 * u ^ 3 + 7 * u ^ 2 + 3 * u) + 3 := by ring
  rw [heq]
  omega

lemma coprime_parameter (s : ℕ) : Nat.Coprime (s ^ 4 + s ^ 2 + 1) s := by
  have heq : s ^ 4 + s ^ 2 + 1 = 1 + s * (s ^ 3 + s) := by ring
  rw [heq, Nat.coprime_add_mul_left_left]
  simp

theorem infinitely_many :
    Set.Infinite {n : ℕ | n % 4 = 3 ∧ ¬ IsSquare n ∧ 0 < a n} := by
  let f : ℕ → ℕ := fun u => (2 * u + 1) ^ 4 + (2 * u + 1) ^ 2 + 1
  have hm : StrictMono f := by
    intro u v huv
    dsimp [f]
    gcongr
  have hi : Set.Infinite (Set.range f) := Set.infinite_range_of_injective hm.injective
  apply hi.mono
  rintro n ⟨u, rfl⟩
  refine ⟨residue u, nonsquare (2 * u + 1) (by omega), ?_⟩
  apply (OMA.R_oeis_a281659_R1.pos_iff _).mpr
  exact ⟨_, 1, _, 0, representation (2 * u + 1)⟩


theorem unbounded_squarefree_classes (B : ℕ) :
    ∃ b k x y z w : ℕ, B < b ∧ Squarefree b ∧ b % 4 = 3 ∧
      P (k ^ 2 * b) x y z w := by
  let m := ∏ i ∈ Finset.range (B + 1), (2 * i + 1)
  have hm : Odd m := by
    apply Nat.odd_iff.mpr
    dsimp [m]
    rw [Finset.prod_nat_mod]
    simp [Nat.add_mod]
  have hmpos : 0 < m := by
    obtain ⟨i, hi⟩ := hm
    omega
  let n := m ^ 4 + m ^ 2 + 1
  have hnmod : n % 4 = 3 := by
    obtain ⟨u, hu⟩ := hm
    have hu' : m = 2 * u + 1 := by omega
    simpa only [n, hu'] using residue u
  have hnodd : Odd n := Nat.odd_iff.mpr (by omega)
  obtain ⟨b, k, hkb, hfree⟩ := Nat.sq_mul_squarefree n
  have hoddprod : Odd (k ^ 2 * b) := by simpa only [hkb] using hnodd
  have hbodd : Odd b := (Nat.odd_mul.mp hoddprod).2
  have hkodd : Odd k := by
    simpa [pow_two, Nat.odd_mul] using (Nat.odd_mul.mp hoddprod).1
  have hkmod : k ^ 2 % 4 = 1 := by
    obtain ⟨u, hu⟩ := hkodd
    have heq : k ^ 2 = 4 * (u ^ 2 + u) + 1 := by rw [hu]; ring
    rw [heq]
    omega
  have hbmod : b % 4 = 3 := by
    rw [← hkb, Nat.mul_mod, hkmod] at hnmod
    simpa using hnmod
  have hbdiv : b ∣ n := by
    rw [← hkb]
    exact dvd_mul_left _ _
  have hbco : Nat.Coprime b m := Nat.Coprime.of_dvd_left hbdiv (coprime_parameter m)
  have hbound : B < b := by
    by_contra h
    have hbB : b ≤ B := by omega
    obtain ⟨i, hi⟩ := hbodd
    have hi' : b = 2 * i + 1 := by omega
    have himem : i ∈ Finset.range (B + 1) := by simp; omega
    have hd : 2 * i + 1 ∣ m := Finset.dvd_prod_of_mem (fun j => 2 * j + 1) himem
    have hb1 := hbco.eq_one_of_dvd (show b ∣ m by simpa only [← hi'] using hd)
    omega
  refine ⟨b, k, m ^ 2, 1, m, 0, hbound, hfree, hbmod, ?_⟩
  simpa only [hkb] using representation m

end ThreeModFour

namespace ElevenModTwelve

lemma representation (u : ℕ) :
    P (9 + ((6 * u + 7) ^ 2 + 2) ^ 2 + (6 * u + 5) ^ 2 + (6 * u + 8) ^ 2)
      3 ((6 * u + 7) ^ 2 + 2) (6 * u + 5) (6 * u + 8) := by
  refine ⟨⟨9 + 4 * ((6 * u + 7) ^ 2 + 2), ?_⟩, ?_⟩ <;> ring

lemma residue (u : ℕ) :
    (9 + ((6 * u + 7) ^ 2 + 2) ^ 2 + (6 * u + 5) ^ 2 + (6 * u + 8) ^ 2) % 12 = 11 := by
  have heq : 9 + ((6 * u + 7) ^ 2 + 2) ^ 2 + (6 * u + 5) ^ 2 + (6 * u + 8) ^ 2 =
      12 * (108 * u ^ 4 + 504 * u ^ 3 + 900 * u ^ 2 + 727 * u + 224) + 11 := by ring
  rw [heq]
  omega

lemma nonsquare (u : ℕ) :
    ¬ IsSquare (9 + ((6 * u + 7) ^ 2 + 2) ^ 2 + (6 * u + 5) ^ 2 + (6 * u + 8) ^ 2) := by
  let n := 9 + ((6 * u + 7) ^ 2 + 2) ^ 2 + (6 * u + 5) ^ 2 + (6 * u + 8) ^ 2
  have hlo : ((6 * u + 7) ^ 2 + 2) ^ 2 < n := by dsimp [n]; omega
  have hhi : n < ((6 * u + 7) ^ 2 + 3) ^ 2 := by
    have heq : n + (12 * u + 5) = ((6 * u + 7) ^ 2 + 3) ^ 2 := by dsimp [n]; ring
    omega
  rintro ⟨r, hr⟩
  change n = r * r at hr
  by_cases h : r ≤ (6 * u + 7) ^ 2 + 2
  · have hb := Nat.mul_self_le_mul_self h
    have hpow : ((6 * u + 7) ^ 2 + 2) * ((6 * u + 7) ^ 2 + 2) =
        ((6 * u + 7) ^ 2 + 2) ^ 2 := by ring
    rw [hpow] at hb
    omega
  · have h' : (6 * u + 7) ^ 2 + 3 ≤ r := by omega
    have hb := Nat.mul_self_le_mul_self h'
    have hpow : ((6 * u + 7) ^ 2 + 3) * ((6 * u + 7) ^ 2 + 3) =
        ((6 * u + 7) ^ 2 + 3) ^ 2 := by ring
    rw [hpow] at hb
    omega

theorem infinitely_many :
    Set.Infinite {n : ℕ | n % 12 = 11 ∧ ¬ IsSquare n ∧ 0 < a n} := by
  let f : ℕ → ℕ := fun u =>
    9 + ((6 * u + 7) ^ 2 + 2) ^ 2 + (6 * u + 5) ^ 2 + (6 * u + 8) ^ 2
  have hm : StrictMono f := by
    intro u v huv
    dsimp [f]
    gcongr
  have hi : Set.Infinite (Set.range f) := Set.infinite_range_of_injective hm.injective
  apply hi.mono
  rintro n ⟨u, rfl⟩
  refine ⟨residue u, nonsquare u, ?_⟩
  apply (OMA.R_oeis_a281659_R1.pos_iff _).mpr
  exact ⟨3, _, _, _, representation u⟩


lemma residue_odd_parameter (u : ℕ) (hu : Odd u) :
    (9 + ((6 * u + 7) ^ 2 + 2) ^ 2 + (6 * u + 5) ^ 2 + (6 * u + 8) ^ 2) % 24 = 23 := by
  have heq : 9 + ((6 * u + 7) ^ 2 + 2) ^ 2 + (6 * u + 5) ^ 2 + (6 * u + 8) ^ 2 =
      24 * (54 * u ^ 4 + 252 * u ^ 3 + 450 * u ^ 2 + 363 * u + 112) + 12 * u + 11 := by ring
  rw [heq]
  have hpar := Nat.odd_iff.mp hu
  omega

theorem unbounded_squarefree_classes (B : ℕ) :
    ∃ b k x y z w : ℕ, B < b ∧ Squarefree b ∧ b % 24 = 23 ∧
      P (k ^ 2 * b) x y z w := by
  let m := ∏ i ∈ Finset.range (B + 1), (6 * i + 5)
  have hm6 : m % 6 = 1 ∨ m % 6 = 5 := by
    have all_sets (s : Finset ℕ) :
        (∏ i ∈ s, (6 * i + 5)) % 6 = 1 ∨ (∏ i ∈ s, (6 * i + 5)) % 6 = 5 := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.prod_insert hi, Nat.mul_mod]
        have hterm : (6 * i + 5) % 6 = 5 := by omega
        rw [hterm]
        rcases ih with h | h <;> rw [h] <;> norm_num
    exact all_sets _
  have hmpos : 0 < m := by rcases hm6 with h | h <;> omega
  have hmsq : 0 < m ^ 2 := by positivity
  have hmpow : m ^ 2 % 6 = 1 := by
    rw [Nat.pow_mod]
    rcases hm6 with h | h <;> rw [h]
  have hmpow12 : m ^ 2 % 12 = 1 := by
    let q := m / 6
    rcases hm6 with h | h
    · have hd : m = 6 * q + 1 := by dsimp [q]; omega
      have heq : m ^ 2 = 12 * (3 * q ^ 2 + q) + 1 := by rw [hd]; ring
      rw [heq]
      omega
    · have hd : m = 6 * q + 5 := by dsimp [q]; omega
      have heq : m ^ 2 = 12 * (3 * q ^ 2 + 5 * q + 2) + 1 := by rw [hd]; ring
      rw [heq]
      omega
  have hmc : Nat.Coprime m 6 := by
    apply Nat.coprime_prod_left_iff.mpr
    intro i _
    have heq : 6 * i + 5 = 5 + 6 * i := by omega
    rw [heq, Nat.coprime_add_mul_left_left]
    decide
  have h2 : Nat.Coprime 2 m := Nat.Coprime.of_dvd_left (by decide : 2 ∣ 6) hmc.symm
  have h3 : Nat.Coprime 3 m := Nat.Coprime.of_dvd_left (by decide : 3 ∣ 6) hmc.symm
  have hm18 : Nat.Coprime 18 m := by
    exact Nat.Coprime.mul_left h2 (Nat.Coprime.pow_left 2 h3)
  let u := (13 * m ^ 2 - 7) / 6
  have hc : 6 * u + 7 = 13 * m ^ 2 := by dsimp [u]; omega
  have huodd : Odd u := Nat.odd_iff.mpr (by omega)
  let n := 9 + ((6 * u + 7) ^ 2 + 2) ^ 2 + (6 * u + 5) ^ 2 + (6 * u + 8) ^ 2
  have hnmod : n % 24 = 23 := residue_odd_parameter u huodd
  have hrel : n + 2 * (6 * u + 7) = (6 * u + 7) ^ 4 + 6 * (6 * u + 7) ^ 2 + 18 := by
    dsimp [n]
    ring
  rw [hc] at hrel
  have heq : n + m * (26 * m) = 18 + m * (28561 * m ^ 7 + 1014 * m ^ 3) := by
    calc
      _ = n + 2 * (13 * m ^ 2) := by ring
      _ = (13 * m ^ 2) ^ 4 + 6 * (13 * m ^ 2) ^ 2 + 18 := hrel
      _ = _ := by ring
  have hnco : Nat.Coprime n m := by
    have h : Nat.Coprime (n + m * (26 * m)) m := by
      rw [heq, Nat.coprime_add_mul_left_left]
      exact hm18
    exact (Nat.coprime_add_mul_left_left n m (26 * m)).mp h
  obtain ⟨b, k, hkb, hfree⟩ := Nat.sq_mul_squarefree n
  have hbmod : b % 24 = 23 := by
    have hprod : (k ^ 2 * b) % 24 = 23 := by simpa only [hkb] using hnmod
    rw [Nat.mul_mod, Nat.pow_mod] at hprod
    generalize hr : k % 24 = r at hprod
    have hrange : r < 24 := by rw [← hr]; exact Nat.mod_lt _ (by decide)
    interval_cases r <;> norm_num at hprod <;> omega
  have hbdiv : b ∣ n := by
    rw [← hkb]
    exact dvd_mul_left _ _
  have hbco : Nat.Coprime b m := Nat.Coprime.of_dvd_left hbdiv hnco
  have hbound : B < b := by
    by_contra h
    have hbB : b ≤ B := by omega
    let i := (b - 5) / 6
    have hi : b = 6 * i + 5 := by dsimp [i]; omega
    have himem : i ∈ Finset.range (B + 1) := by simp; omega
    have hd : 6 * i + 5 ∣ m := Finset.dvd_prod_of_mem (fun j => 6 * j + 5) himem
    have hb1 := hbco.eq_one_of_dvd (show b ∣ m by simpa only [← hi] using hd)
    omega
  refine ⟨b, k, 3, (6 * u + 7) ^ 2 + 2, 6 * u + 5, 6 * u + 8, hbound, hfree, hbmod, ?_⟩
  simpa only [hkb] using representation u

end ElevenModTwelve

namespace SeventyOne

lemma square_mod_eight (v : ℕ) : v ^ 2 % 8 ∈ ({0, 1, 4} : Finset ℕ) := by
  have hv : v % 8 < 8 := Nat.mod_lt _ (by decide)
  rw [Nat.pow_mod]
  generalize heq : v % 8 = t at *
  interval_cases t <;> decide

lemma square_mod_sixteen (v : ℕ) : v ^ 2 % 16 ∈ ({0, 1, 4, 9} : Finset ℕ) := by
  have hv : v % 16 < 16 := Nat.mod_lt _ (by decide)
  rw [Nat.pow_mod]
  generalize heq : v % 16 = t at *
  interval_cases t <;> decide

lemma no_three_squares (x y z : ℕ) : (x ^ 2 + y ^ 2 + z ^ 2) % 8 ≠ 7 := by
  have check : ∀ X ∈ ({0, 1, 4} : Finset ℕ), ∀ Y ∈ ({0, 1, 4} : Finset ℕ),
      ∀ Z ∈ ({0, 1, 4} : Finset ℕ), (X + Y + Z) % 8 ≠ 7 := by decide +kernel
  have h := check _ (square_mod_eight x) _ (square_mod_eight y) _ (square_mod_eight z)
  simpa only [Nat.add_mod, Nat.mod_mod] using h

lemma coordinates_positive (n x y z w : ℕ) (hn : n % 8 = 7)
    (hs : x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n) :
    0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < w := by
  have hx : x ≠ 0 := by
    intro h
    subst x
    exact no_three_squares y z w (by simpa using (congrArg (fun v : ℕ => v % 8) hs).trans hn)
  have hy : y ≠ 0 := by
    intro h
    subst y
    exact no_three_squares x z w (by simpa using (congrArg (fun v : ℕ => v % 8) hs).trans hn)
  have hz : z ≠ 0 := by
    intro h
    subst z
    exact no_three_squares x y w (by simpa using (congrArg (fun v : ℕ => v % 8) hs).trans hn)
  have hw : w ≠ 0 := by
    intro h
    subst w
    exact no_three_squares x y z (by simpa using (congrArg (fun v : ℕ => v % 8) hs).trans hn)
  exact ⟨Nat.pos_of_ne_zero hx, Nat.pos_of_ne_zero hy, Nat.pos_of_ne_zero hz, Nat.pos_of_ne_zero hw⟩

lemma first_coordinate_odd (n x y z w : ℕ) (hn : n % 8 = 7) (hP : P n x y z w) : Odd x := by
  obtain ⟨⟨r, hr⟩, hs⟩ := hP
  have check : ∀ X ∈ ({0, 1, 4, 9} : Finset ℕ), ∀ Y ∈ ({0, 1, 4, 9} : Finset ℕ),
      ∀ Z ∈ ({0, 1, 4, 9} : Finset ℕ), ∀ W ∈ ({0, 1, 4, 9} : Finset ℕ),
      ∀ R ∈ ({0, 1, 4, 9} : Finset ℕ),
      (X + Y + Z + W) % 8 = 7 → (9 * X + 16 * Y + 24 * Z + 48 * W) % 16 = R →
      X % 2 = 1 := by decide +kernel
  have mod_eight (v : ℕ) : (v % 16) % 8 = v % 8 := Nat.mod_mod_of_dvd v (by decide)
  have hnorm : (x ^ 2 % 16 + y ^ 2 % 16 + z ^ 2 % 16 + w ^ 2 % 16) % 8 = 7 := by
    have heq : (x ^ 2 % 16 + y ^ 2 % 16 + z ^ 2 % 16 + w ^ 2 % 16) % 8 =
        (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) % 8 := by
      simp only [Nat.add_mod, mod_eight, Nat.mod_mod]
    exact heq.trans ((congrArg (fun v : ℕ => v % 8) hs).trans hn)
  have hweighted :
      (9 * (x ^ 2 % 16) + 16 * (y ^ 2 % 16) + 24 * (z ^ 2 % 16) + 48 * (w ^ 2 % 16)) % 16 =
        r ^ 2 % 16 := by
    have heq : 9 * x ^ 2 + 16 * y ^ 2 + 24 * z ^ 2 + 48 * w ^ 2 = r ^ 2 := by
      simpa only [pow_two] using hr
    simpa [Nat.add_mod, Nat.mul_mod] using congrArg (fun v : ℕ => v % 16) heq
  have hxmod := check _ (square_mod_sixteen x) _ (square_mod_sixteen y)
    _ (square_mod_sixteen z) _ (square_mod_sixteen w) _ (square_mod_sixteen r) hnorm hweighted
  have hxmod2 : x ^ 2 % 2 = 1 := by
    simpa only [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 16)] using hxmod
  apply Nat.odd_iff.mpr
  by_contra h
  have heven : x % 2 = 0 := by have ht := Nat.mod_lt x (by decide : 0 < 2); omega
  simp [Nat.pow_mod, heven] at hxmod2

lemma odd_square_mod_eight (k : ℕ) (hk : Odd k) : k ^ 2 % 8 = 1 := by
  have hpar : (k % 8) % 2 = 1 := by
    simpa only [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8)] using Nat.odd_iff.mp hk
  have hbound : k % 8 < 8 := Nat.mod_lt _ (by decide)
  rw [Nat.pow_mod]
  generalize heq : k % 8 = t at *
  interval_cases t <;> norm_num at *

theorem exceptional_class_structure (k x y z w : ℕ) (hk : Odd k)
    (hP : P (71 * k ^ 2) x y z w) : Odd x ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < w := by
  have hn : (71 * k ^ 2) % 8 = 7 := by simp [Nat.mul_mod, odd_square_mod_eight k hk]
  exact ⟨first_coordinate_odd _ x y z w hn hP,
    coordinates_positive _ x y z w hn hP.2⟩

end SeventyOne

namespace EightyFive

lemma forbidden_ternary_residues (d z w : ℕ) :
    (d ^ 2 + 3 * z ^ 2 + 5 * w ^ 2) % 25 ≠ 10 ∧
    (d ^ 2 + 3 * z ^ 2 + 5 * w ^ 2) % 25 ≠ 15 := by
  have check : ∀ D Z W : Fin 25,
      (D.val ^ 2 + 3 * Z.val ^ 2 + 5 * W.val ^ 2) % 25 ≠ 10 ∧
      (D.val ^ 2 + 3 * Z.val ^ 2 + 5 * W.val ^ 2) % 25 ≠ 15 := by decide +kernel
  have h := check ⟨d % 25, Nat.mod_lt _ (by decide)⟩
    ⟨z % 25, Nat.mod_lt _ (by decide)⟩ ⟨w % 25, Nat.mod_lt _ (by decide)⟩
  simpa [Nat.add_mod, Nat.mul_mod, Nat.pow_mod] using h

lemma exceptional_residue (p : ℕ) (hp : p % 5 ≠ 0) :
    (85 * p ^ 2) % 25 = 10 ∨ (85 * p ^ 2) % 25 = 15 := by
  have hpar : (p % 25) % 5 ≠ 0 := by
    simpa only [Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 25)] using hp
  have hbound : p % 25 < 25 := Nat.mod_lt _ (by decide)
  simp only [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod]
  generalize heq : p % 25 = t at *
  interval_cases t <;> norm_num at *

lemma ternary_of_product (x y z w : ℕ) (hp : x * y = z ^ 2 + 2 * w ^ 2) :
    ∃ d : ℕ, d ^ 2 + 3 * z ^ 2 + 5 * w ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 := by
  rcases le_total x y with h | h
  · let d := y - x
    have hd : d + x = y := Nat.sub_add_cancel h
    refine ⟨d, ?_⟩
    rw [← hd] at hp ⊢
    nlinarith only [hp]
  · let d := x - y
    have hd : d + y = x := Nat.sub_add_cancel h
    refine ⟨d, ?_⟩
    rw [← hd] at hp ⊢
    nlinarith only [hp]

theorem no_product_construction (p : ℕ) (hp : p % 5 ≠ 0) :
    ¬ ∃ x y z w : ℕ,
      x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 85 * p ^ 2 ∧ x * y = z ^ 2 + 2 * w ^ 2 := by
  rintro ⟨x, y, z, w, hn, hprod⟩
  obtain ⟨d, hd⟩ := ternary_of_product x y z w hprod
  rw [hn] at hd
  have hbad := forbidden_ternary_residues d z w
  have hres := exceptional_residue p hp
  rw [hd] at hbad
  rcases hres with h | h <;> omega

theorem square_root_not_linear_sum (p x y z w r : ℕ) (hp : p % 5 ≠ 0)
    (hn : x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 85 * p ^ 2)
    (hr : 9 * x ^ 2 + 16 * y ^ 2 + 24 * z ^ 2 + 48 * w ^ 2 = r ^ 2) :
    r ≠ 3 * x + 4 * y := by
  intro heq
  rw [heq] at hr
  have hprod : x * y = z ^ 2 + 2 * w ^ 2 := by nlinarith only [hr]
  exact no_product_construction p hp ⟨x, y, z, w, hn, hprod⟩

end EightyFive

namespace Secant

lemma plane_identity (a12 a13 a23 b12 b13 b23 : ℤ) :
    let c1 := a13 * b12 - a12 * b13
    let c2 := a12 * b23 - a23 * b12
    let c3 := a23 * b13 - a13 * b23
    let u := c2 * c3
    let v := c1 * c3
    let w := c1 * c2
    (a12 * u * v + a13 * u * w + a23 * v * w = 0) ∧
      (b12 * u * v + b13 * u * w + b23 * v * w = 0) := by
  dsimp
  constructor <;> ring

lemma prime_210731 : Nat.Prime 210731 := by norm_num

lemma new_71_prime_case : P (71 * 210731 ^ 2) 655647 1191046 33595 1141641 := by
  refine ⟨⟨9442135, ?_⟩, ?_⟩ <;> norm_num

lemma prime_1231 : Nat.Prime 1231 := by norm_num

lemma new_85_prime_case : P (85 * 1231 ^ 2) 10240 3680 962 3079 := by
  refine ⟨⟨40468, ?_⟩, ?_⟩ <;> norm_num

end Secant

namespace Tangent

lemma quartic_modEq (c0 c1 c2 c3 c4 q u v : ℕ) (h : Nat.ModEq q u v) :
    Nat.ModEq q (c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3 + c4 * u ^ 4)
      (c0 + c1 * v + c2 * v ^ 2 + c3 * v ^ 3 + c4 * v ^ 4) := by
  exact ((((Nat.ModEq.refl c0).add ((Nat.ModEq.refl c1).mul h)).add
    ((Nat.ModEq.refl c2).mul (h.pow 2))).add
    ((Nat.ModEq.refl c3).mul (h.pow 3))).add ((Nat.ModEq.refl c4).mul (h.pow 4))

theorem exists_coprime_value (f : ℕ → ℕ)
    (hcong : ∀ q u v : ℕ, Nat.ModEq q u v → Nat.ModEq q (f u) (f v))
    (h01 : Nat.Coprime (f 0) (f 1)) (m : ℕ) (hm : 0 < m) :
    ∃ t : ℕ, Nat.Coprime (f t) m := by
  let a := f 0
  let e := m.factorial
  let t := (m - 1) * a ^ e + 1
  refine ⟨t, ?_⟩
  by_contra hbad
  have hgcd : Nat.gcd (f t) m ≠ 1 := hbad
  obtain ⟨q, hq, hqgcd⟩ := Nat.exists_prime_and_dvd hgcd
  have hqf : q ∣ f t := hqgcd.trans (Nat.gcd_dvd_left _ _)
  have hqm : q ∣ m := hqgcd.trans (Nat.gcd_dvd_right _ _)
  by_cases hqa : q ∣ a
  · have hpower : q ∣ a ^ e := dvd_pow hqa (Nat.factorial_pos m).ne'
    have ht1 : Nat.ModEq q t 1 := by
      change t % q = 1 % q
      simp [t, Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd hpower]
    have heval := hcong q t 1 ht1
    have hqf1 : q ∣ f 1 := (heval.dvd_iff (dvd_refl q)).mp hqf
    have hg : Nat.gcd (f 0) (f 1) = 1 := h01
    have hqone : q ∣ 1 := by
      rw [← hg]
      exact Nat.dvd_gcd hqa hqf1
    exact hq.not_dvd_one hqone
  · have hco : Nat.Coprime a q := (hq.coprime_iff_not_dvd.mpr hqa).symm
    have hfermat := Nat.ModEq.pow_card_sub_one_eq_one hq hco
    have hqle : q ≤ m := Nat.le_of_dvd hm hqm
    have hdiv : q - 1 ∣ e := Nat.dvd_factorial (by have := hq.two_le; omega) (by omega)
    obtain ⟨d, hd⟩ := hdiv
    have hpowe : Nat.ModEq q (a ^ e) 1 := by
      rw [hd, pow_mul]
      simpa only [one_pow] using hfermat.pow d
    have hstep := ((Nat.ModEq.refl (m - 1)).mul hpowe).add (Nat.ModEq.refl 1)
    have htm : Nat.ModEq q t m := by
      simpa only [t, mul_one, Nat.sub_add_cancel (by omega : 1 ≤ m)] using hstep
    have hqt : q ∣ t := (htm.dvd_iff (dvd_refl q)).mpr hqm
    have ht0 : Nat.ModEq q t 0 := by
      change t % q = 0 % q
      simpa only [Nat.zero_mod] using Nat.mod_eq_zero_of_dvd hqt
    have heval := hcong q t 0 ht0
    exact hqa ((heval.dvd_iff (dvd_refl q)).mp hqf)

lemma integer_to_natural (b k : ℕ)
    (h : ∃ x y z w r : ℤ,
      x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (b : ℤ) * (k : ℤ) ^ 2 ∧
      9 * x ^ 2 + 16 * y ^ 2 + 24 * z ^ 2 + 48 * w ^ 2 = r ^ 2) :
    ∃ x y z w : ℕ, P (b * k ^ 2) x y z w := by
  obtain ⟨x, y, z, w, r, hn, hr⟩ := h
  refine ⟨x.natAbs, y.natAbs, z.natAbs, w.natAbs, ?_, ?_⟩
  · have hs : 9 * x.natAbs ^ 2 + 16 * y.natAbs ^ 2 + 24 * z.natAbs ^ 2 + 48 * w.natAbs ^ 2 =
        r.natAbs ^ 2 := by
      apply Int.ofNat_inj.mp
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        Int.natCast_natAbs, sq_abs] using hr
    exact ⟨r.natAbs, by simpa only [pow_two] using hs⟩
  · apply Int.ofNat_inj.mp
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Int.natCast_natAbs, sq_abs] using hn

lemma integer_family_71 (t : ℤ) :
    ∃ x y z w r : ℤ,
      x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 71 * (219303 + 1995144 * t + 6916588 * t ^ 2 + 10812304 * t ^ 3 + 6420060 * t ^ 4) ^ 2 ∧
      9 * x ^ 2 + 16 * y ^ 2 + 24 * z ^ 2 + 48 * w ^ 2 = r ^ 2 := by
  refine ⟨93987 + 2034792 * t + 11177340 * t ^ 2 + 23773648 * t ^ 3 + 17666060 * t ^ 4, 1190502 + 11421456 * t + 40763352 * t ^ 2 + 64349856 * t ^ 3 + 38020440 * t ^ 4, 31329 + 989784 * t + 5622068 * t ^ 2 + 11801648 * t ^ 3 + 8551876 * t ^ 4, 1409805 + 12232824 * t + 40179140 * t ^ 2 + 59243504 * t ^ 3 + 33100468 * t ^ 4, 10871163 + 96385704 * t + 324655452 * t ^ 2 + 492247632 * t ^ 3 + 283343724 * t ^ 4, ?_, ?_⟩ <;> ring

lemma natural_family_71 (t : ℕ) :
    let k : ℕ := 219303 + 1995144 * t + 6916588 * t ^ 2 + 10812304 * t ^ 3 + 6420060 * t ^ 4
    ∃ x y z w : ℕ, P (71 * k ^ 2) x y z w := by
  apply integer_to_natural 71 (219303 + 1995144 * t + 6916588 * t ^ 2 + 10812304 * t ^ 3 + 6420060 * t ^ 4)
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
    integer_family_71 (t : ℤ)

theorem arbitrarily_rough_71 (m : ℕ) (hm : 0 < m) :
    ∃ k : ℕ, Odd k ∧ 1 < k ∧ Nat.Coprime k m ∧
      ∃ x y z w : ℕ, P (71 * k ^ 2) x y z w := by
  let f : ℕ → ℕ := fun t => 219303 + 1995144 * t + 6916588 * t ^ 2 + 10812304 * t ^ 3 + 6420060 * t ^ 4
  have hcong : ∀ q u v : ℕ, Nat.ModEq q u v → Nat.ModEq q (f u) (f v) := by
    intro q u v h
    exact quartic_modEq 219303 1995144 6916588 10812304 6420060 q u v h
  have h01 : Nat.Coprime (f 0) (f 1) := by norm_num [f]
  obtain ⟨t, ht⟩ := exists_coprime_value f hcong h01 (2 * m) (by positivity)
  have hodd : Odd (f t) := Nat.coprime_two_right.mp
    (Nat.Coprime.of_dvd_right (dvd_mul_right 2 m) ht)
  have hco : Nat.Coprime (f t) m := Nat.Coprime.of_dvd_right (dvd_mul_left m 2) ht
  refine ⟨f t, hodd, ?_, hco, ?_⟩
  · dsimp [f]
    omega
  · exact natural_family_71 t


lemma integer_family_85 (t : ℤ) :
    ∃ x y z w r : ℤ,
      x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 85 * (847 + 3696 * t + 5688 * t ^ 2 + 3648 * t ^ 3 + 896 * t ^ 4) ^ 2 ∧
      9 * x ^ 2 + 16 * y ^ 2 + 24 * z ^ 2 + 48 * w ^ 2 = r ^ 2 := by
  refine ⟨3872 + 21560 * t + 40644 * t ^ 2 + 30496 * t ^ 3 + 7744 * t ^ 4, 6776 + 26862 * t + 34388 * t ^ 2 + 15072 * t ^ 3 + 1472 * t ^ 4, (-242) + (-946) * t + (-1500) * t ^ 2 + (-416) * t ^ 3 + 704 * t ^ 4, 121 + 3036 * t + 8836 * t ^ 2 + 8352 * t ^ 3 + 2368 * t ^ 4, 29524 + 124872 * t + 186436 * t ^ 2 + 117024 * t ^ 3 + 29248 * t ^ 4, ?_, ?_⟩ <;> ring

lemma natural_family_85 (t : ℕ) :
    let k : ℕ := 847 + 3696 * t + 5688 * t ^ 2 + 3648 * t ^ 3 + 896 * t ^ 4
    ∃ x y z w : ℕ, P (85 * k ^ 2) x y z w := by
  apply integer_to_natural 85 (847 + 3696 * t + 5688 * t ^ 2 + 3648 * t ^ 3 + 896 * t ^ 4)
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
    integer_family_85 (t : ℤ)

theorem arbitrarily_rough_85 (m : ℕ) (hm : 0 < m) :
    ∃ k : ℕ, Odd k ∧ 1 < k ∧ Nat.Coprime k m ∧
      ∃ x y z w : ℕ, P (85 * k ^ 2) x y z w := by
  let f : ℕ → ℕ := fun t => 847 + 3696 * t + 5688 * t ^ 2 + 3648 * t ^ 3 + 896 * t ^ 4
  have hcong : ∀ q u v : ℕ, Nat.ModEq q u v → Nat.ModEq q (f u) (f v) := by
    intro q u v h
    exact quartic_modEq 847 3696 5688 3648 896 q u v h
  have h01 : Nat.Coprime (f 0) (f 1) := by norm_num [f]
  obtain ⟨t, ht⟩ := exists_coprime_value f hcong h01 (2 * m) (by positivity)
  have hodd : Odd (f t) := Nat.coprime_two_right.mp
    (Nat.Coprime.of_dvd_right (dvd_mul_right 2 m) ht)
  have hco : Nat.Coprime (f t) m := Nat.Coprime.of_dvd_right (dvd_mul_left m 2) ht
  refine ⟨f t, hodd, ?_, hco, ?_⟩
  · dsimp [f]
    omega
  · exact natural_family_85 t

end Tangent

namespace Modular

lemma divide_representation_modulo (b k m : ℕ) (hco : k.Coprime m)
    (hP : ∃ x y z w : ℕ, P (b * k ^ 2) x y z w) :
    ∃ x y z w r : ZMod m,
      x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = b ∧
      9 * x ^ 2 + 16 * y ^ 2 + 24 * z ^ 2 + 48 * w ^ 2 = r ^ 2 := by
  obtain ⟨x, y, z, w, ⟨⟨r, hr⟩, hn⟩⟩ := hP
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime k m).mpr hco
  let v : ZMod m := ↑(u⁻¹)
  have hv : v * (k : ZMod m) = 1 := by
    change ↑(u⁻¹) * (k : ZMod m) = 1
    rw [← hu]
    exact u.inv_mul
  have hnorm : (x : ZMod m) ^ 2 + (y : ZMod m) ^ 2 +
      (z : ZMod m) ^ 2 + (w : ZMod m) ^ 2 = (b : ZMod m) * (k : ZMod m) ^ 2 := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using
      congrArg (fun a : ℕ => (a : ZMod m)) hn
  have hroot : 9 * (x : ZMod m) ^ 2 + 16 * (y : ZMod m) ^ 2 +
      24 * (z : ZMod m) ^ 2 + 48 * (w : ZMod m) ^ 2 = (r : ZMod m) ^ 2 := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      congrArg (fun a : ℕ => (a : ZMod m))
        (show 9 * x ^ 2 + 16 * y ^ 2 + 24 * z ^ 2 + 48 * w ^ 2 = r ^ 2 by simpa [pow_two] using hr)
  refine ⟨v * x, v * y, v * z, v * w, v * r, ?_, ?_⟩
  · calc
      (v * x) ^ 2 + (v * y) ^ 2 + (v * z) ^ 2 + (v * w) ^ 2 =
          v ^ 2 * ((x : ZMod m) ^ 2 + (y : ZMod m) ^ 2 + (z : ZMod m) ^ 2 + (w : ZMod m) ^ 2) := by ring
      _ = v ^ 2 * ((b : ZMod m) * (k : ZMod m) ^ 2) := by rw [hnorm]
      _ = (b : ZMod m) * (v * k) ^ 2 := by ring
      _ = b := by rw [hv]; ring
  · calc
      9 * (v * x) ^ 2 + 16 * (v * y) ^ 2 + 24 * (v * z) ^ 2 + 48 * (v * w) ^ 2 =
          v ^ 2 * (9 * (x : ZMod m) ^ 2 + 16 * (y : ZMod m) ^ 2 +
            24 * (z : ZMod m) ^ 2 + 48 * (w : ZMod m) ^ 2) := by ring
      _ = v ^ 2 * (r : ZMod m) ^ 2 := by rw [hroot]
      _ = (v * r) ^ 2 := by ring

theorem seventy_one (m : ℕ) (hm : 0 < m) :
    ∃ x y z w r : ZMod m,
      x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 71 ∧
      9 * x ^ 2 + 16 * y ^ 2 + 24 * z ^ 2 + 48 * w ^ 2 = r ^ 2 := by
  obtain ⟨k, _, _, hco, hP⟩ := OMA.R_oeis_a281659_R1_H2_R2.Tangent.arbitrarily_rough_71 m hm
  exact divide_representation_modulo 71 k m hco hP

theorem eighty_five (m : ℕ) (hm : 0 < m) :
    ∃ x y z w r : ZMod m,
      x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 85 ∧
      9 * x ^ 2 + 16 * y ^ 2 + 24 * z ^ 2 + 48 * w ^ 2 = r ^ 2 := by
  obtain ⟨k, _, _, hco, hP⟩ := OMA.R_oeis_a281659_R1_H2_R2.Tangent.arbitrarily_rough_85 m hm
  exact divide_representation_modulo 85 k m hco hP

end Modular

end OMA.R_oeis_a281659_R1_H2_R2
