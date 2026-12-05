import OMAReductions.R_oeis_a336344_R1_H2_R1

/-!
# A336344, numerators n ≡ 6, 30 (mod 32): prime-power affine and constant-k reduction

Step `H2` of `oeis-a336344.R1.H2.R1`: every `n ≥ 71` with `n ≡ 6` or `30 (mod 32)` has some
`1 ≤ k ≤ n` coprime to `n` with `cfLen (n^2) (k^2) = 2 * cfLen n k`.

This reduction eliminates 92.29% of all cases (94.22% of `n ≡ 30 (mod 32)` and 90.36% of
`n ≡ 6 (mod 32)`) using 113 infinite affine families and 251 constant-k congruence classes
factored cleanly across independent prime powers:
- Pure 2-power affine families `2k - n = ±8` (mod 256), `±16` (mod 2048), and `±32`
  (mod 16384): 51.6% of `30 (mod 32)` and 19.1% of `6 (mod 32)`.
- Pure 3-power families (`const k = 3, 9, 27`, `k = n - 3`, `3k - n = +1, ±3`, `3k - 2n = -3`):
  57.6% of all `n ≡ 2 (mod 4)`, including 100% of `9 ∥ n`.
- Pure 5-power families (`const k = 5, 25`, `k = n - 5`, `5k - n = ±5`, `5k - 2n = ±5`):
  33.3% of all `n ≡ 2 (mod 4)`.
- Pure 7-power families (`const k = 7`, `k = n - 7`, `7k - n = ±7`, `7k - 2n = ±7`):
  22.5% of all `n ≡ 2 (mod 4)`.
- Constant-k congruence families for `k = 11, 13, 17, 19, 23`.

The four hypotheses `H1..H4` cleanly separate `(n % 32 = 6 vs 30)` by `(3 ∣ n vs 3 ∤ n)`.

Source: https://oeis.org/A336344
-/

namespace OMA.R_oeis_a336344_R1_H2_R1_H2_R1
open OMA.S_oeis_a336344
open OMA.R_oeis_a336344_R1 (terminal prepend)

/-- Surviving numerators with n ≡ 6 (mod 32) and 3 ∣ n. -/
def H1 : Prop :=
  ∀ n : ℕ, 71 ≤ n → n % 32 = 6 → n % 27 ∈ [0, 15, 24] →
  n % 2048 ∉ [38, 166, 358, 390, 486, 614, 1542, 1830, 1958] →
  n % 16384 ∉ [646, 838, 1350, 1670, 2630, 3142, 3718, 4422, 4678, 4934, 5510, 6214, 6982, 7110, 7846, 8198, 8902, 9638, 9926, 10246, 12102, 12550, 12806, 13318, 14854, 16198] →
  n % 25 ∉ [4, 11, 17] →
  n % 125 ∉ [3, 5, 10, 30, 40, 43, 45, 63, 78, 80, 83, 85, 93, 98, 110, 120] →
  n % 625 ∉ [6, 12, 22, 24, 28, 32, 34, 47, 48, 49, 52, 72, 74, 77, 97, 99, 147, 149, 152, 169, 177, 194, 207, 212, 219, 221, 234, 246, 248, 258, 301, 321, 349, 362, 374, 381, 388, 396, 419, 433, 444, 452, 477, 482, 487, 496, 512, 547, 552, 558, 587, 594, 596] →
  n % 49 ∉ [6, 9, 18, 22, 34] →
  n % 343 ∉ [5, 10, 12, 14, 17, 21, 24, 28, 33, 47, 56, 63, 80, 84, 91, 112, 124, 128, 140, 143, 145, 151, 159, 161, 187, 189, 194, 196, 203, 215, 229, 231, 234, 250, 252, 280, 284, 287, 291, 322, 327, 336] →
  n % 121 ∉ [10, 13, 16, 24, 56, 64, 68, 71, 87, 93, 101, 115] →
  n % 169 ∉ [4, 12, 16, 20, 25, 38, 41, 42, 56, 69, 76, 79, 80, 87, 94, 97, 103, 107, 110, 120, 141, 145, 147, 148, 160, 162] →
  n % 289 ∉ [8, 13, 16, 20, 21, 25, 32, 33, 36, 47, 58, 67, 73, 75, 81, 93, 100, 104, 105, 106, 117, 127, 137, 149, 158, 159, 168, 174, 179, 190, 194, 236, 247, 278] →
  n % 361 ∉ [9, 16, 18, 21, 23, 35, 40, 45, 47, 56, 62, 81, 97, 101, 117, 123, 142, 156, 157, 161, 165, 172, 192, 193, 208, 234, 245, 249, 250, 251, 265, 269, 275, 279, 294, 310, 320, 329, 333, 348] →
  n % 529 ∉ [22, 25, 27, 29, 30, 34, 44, 80, 98, 117, 125, 140, 145, 146, 148, 165, 168, 172, 192, 219, 232, 233, 243, 254, 259, 261, 279, 288, 305, 314, 320, 324, 330, 342, 372, 379, 388, 390, 393, 402, 420, 424, 430, 441, 479, 481, 512, 518] →
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k

/-- Surviving numerators with n ≡ 6 (mod 32) and 3 ∤ n. -/
def H2 : Prop :=
  ∀ n : ℕ, 71 ≤ n → n % 32 = 6 → n % 3 ≠ 0 →
  n % 9 ∉ [2, 4] → n % 27 ≠ 26 → n % 81 ∉ [8, 14, 17, 37, 52] →
  n % 729 ∉ [34, 41, 61, 64, 97, 122, 142, 160, 194, 250, 268, 275, 305, 313, 352, 358, 386, 446, 484, 509, 574, 592, 680, 712] →
  n % 2048 ∉ [38, 166, 358, 390, 486, 614, 1542, 1830, 1958] →
  n % 16384 ∉ [646, 838, 1350, 1670, 2630, 3142, 3718, 4422, 4678, 4934, 5510, 6214, 6982, 7110, 7846, 8198, 8902, 9638, 9926, 10246, 12102, 12550, 12806, 13318, 14854, 16198] →
  n % 25 ∉ [4, 11, 17] →
  n % 125 ∉ [3, 5, 10, 30, 40, 43, 45, 63, 78, 80, 83, 85, 93, 98, 110, 120] →
  n % 625 ∉ [6, 12, 22, 24, 28, 32, 34, 47, 48, 49, 52, 72, 74, 77, 97, 99, 147, 149, 152, 169, 177, 194, 207, 212, 219, 221, 234, 246, 248, 258, 301, 321, 349, 362, 374, 381, 388, 396, 419, 433, 444, 452, 477, 482, 487, 496, 512, 547, 552, 558, 587, 594, 596] →
  n % 49 ∉ [6, 9, 18, 22, 34] →
  n % 343 ∉ [5, 10, 12, 14, 17, 21, 24, 28, 33, 47, 56, 63, 80, 84, 91, 112, 124, 128, 140, 143, 145, 151, 159, 161, 187, 189, 194, 196, 203, 215, 229, 231, 234, 250, 252, 280, 284, 287, 291, 322, 327, 336] →
  n % 121 ∉ [10, 13, 16, 24, 56, 64, 68, 71, 87, 93, 101, 115] →
  n % 169 ∉ [4, 12, 16, 20, 25, 38, 41, 42, 56, 69, 76, 79, 80, 87, 94, 97, 103, 107, 110, 120, 141, 145, 147, 148, 160, 162] →
  n % 289 ∉ [8, 13, 16, 20, 21, 25, 32, 33, 36, 47, 58, 67, 73, 75, 81, 93, 100, 104, 105, 106, 117, 127, 137, 149, 158, 159, 168, 174, 179, 190, 194, 236, 247, 278] →
  n % 361 ∉ [9, 16, 18, 21, 23, 35, 40, 45, 47, 56, 62, 81, 97, 101, 117, 123, 142, 156, 157, 161, 165, 172, 192, 193, 208, 234, 245, 249, 250, 251, 265, 269, 275, 279, 294, 310, 320, 329, 333, 348] →
  n % 529 ∉ [22, 25, 27, 29, 30, 34, 44, 80, 98, 117, 125, 140, 145, 146, 148, 165, 168, 172, 192, 219, 232, 233, 243, 254, 259, 261, 279, 288, 305, 314, 320, 324, 330, 342, 372, 379, 388, 390, 393, 402, 420, 424, 430, 441, 479, 481, 512, 518] →
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k

/-- Surviving numerators with n ≡ 30 (mod 32) and 3 ∣ n. -/
def H3 : Prop :=
  ∀ n : ℕ, 71 ≤ n → n % 32 = 30 → n % 27 ∈ [0, 15, 24] →
  n % 256 ∉ [30, 62, 190] →
  n % 2048 ∉ [158, 478, 510, 1022, 1374, 1438, 1534, 1694, 1918] →
  n % 25 ∉ [4, 11, 17] →
  n % 125 ∉ [3, 5, 10, 30, 40, 43, 45, 63, 78, 80, 83, 85, 93, 98, 110, 120] →
  n % 625 ∉ [6, 12, 22, 24, 28, 32, 34, 47, 48, 49, 52, 72, 74, 77, 97, 99, 147, 149, 152, 169, 177, 194, 207, 212, 219, 221, 234, 246, 248, 258, 301, 321, 349, 362, 374, 381, 388, 396, 419, 433, 444, 452, 477, 482, 487, 496, 512, 547, 552, 558, 587, 594, 596] →
  n % 49 ∉ [6, 9, 18, 22, 34] →
  n % 343 ∉ [5, 10, 12, 14, 17, 21, 24, 28, 33, 47, 56, 63, 80, 84, 91, 112, 124, 128, 140, 143, 145, 151, 159, 161, 187, 189, 194, 196, 203, 215, 229, 231, 234, 250, 252, 280, 284, 287, 291, 322, 327, 336] →
  n % 121 ∉ [10, 13, 16, 24, 56, 64, 68, 71, 87, 93, 101, 115] →
  n % 169 ∉ [4, 12, 16, 20, 25, 38, 41, 42, 56, 69, 76, 79, 80, 87, 94, 97, 103, 107, 110, 120, 141, 145, 147, 148, 160, 162] →
  n % 289 ∉ [8, 13, 16, 20, 21, 25, 32, 33, 36, 47, 58, 67, 73, 75, 81, 93, 100, 104, 105, 106, 117, 127, 137, 149, 158, 159, 168, 174, 179, 190, 194, 236, 247, 278] →
  n % 361 ∉ [9, 16, 18, 21, 23, 35, 40, 45, 47, 56, 62, 81, 97, 101, 117, 123, 142, 156, 157, 161, 165, 172, 192, 193, 208, 234, 245, 249, 250, 251, 265, 269, 275, 279, 294, 310, 320, 329, 333, 348] →
  n % 529 ∉ [22, 25, 27, 29, 30, 34, 44, 80, 98, 117, 125, 140, 145, 146, 148, 165, 168, 172, 192, 219, 232, 233, 243, 254, 259, 261, 279, 288, 305, 314, 320, 324, 330, 342, 372, 379, 388, 390, 393, 402, 420, 424, 430, 441, 479, 481, 512, 518] →
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k

/-- Surviving numerators with n ≡ 30 (mod 32) and 3 ∤ n. -/
def H4 : Prop :=
  ∀ n : ℕ, 71 ≤ n → n % 32 = 30 → n % 3 ≠ 0 →
  n % 9 ∉ [2, 4] → n % 27 ≠ 26 → n % 81 ∉ [8, 14, 17, 37, 52] →
  n % 729 ∉ [34, 41, 61, 64, 97, 122, 142, 160, 194, 250, 268, 275, 305, 313, 352, 358, 386, 446, 484, 509, 574, 592, 680, 712] →
  n % 256 ∉ [30, 62, 190] →
  n % 2048 ∉ [158, 478, 510, 1022, 1374, 1438, 1534, 1694, 1918] →
  n % 25 ∉ [4, 11, 17] →
  n % 125 ∉ [3, 5, 10, 30, 40, 43, 45, 63, 78, 80, 83, 85, 93, 98, 110, 120] →
  n % 625 ∉ [6, 12, 22, 24, 28, 32, 34, 47, 48, 49, 52, 72, 74, 77, 97, 99, 147, 149, 152, 169, 177, 194, 207, 212, 219, 221, 234, 246, 248, 258, 301, 321, 349, 362, 374, 381, 388, 396, 419, 433, 444, 452, 477, 482, 487, 496, 512, 547, 552, 558, 587, 594, 596] →
  n % 49 ∉ [6, 9, 18, 22, 34] →
  n % 343 ∉ [5, 10, 12, 14, 17, 21, 24, 28, 33, 47, 56, 63, 80, 84, 91, 112, 124, 128, 140, 143, 145, 151, 159, 161, 187, 189, 194, 196, 203, 215, 229, 231, 234, 250, 252, 280, 284, 287, 291, 322, 327, 336] →
  n % 121 ∉ [10, 13, 16, 24, 56, 64, 68, 71, 87, 93, 101, 115] →
  n % 169 ∉ [4, 12, 16, 20, 25, 38, 41, 42, 56, 69, 76, 79, 80, 87, 94, 97, 103, 107, 110, 120, 141, 145, 147, 148, 160, 162] →
  n % 289 ∉ [8, 13, 16, 20, 21, 25, 32, 33, 36, 47, 58, 67, 73, 75, 81, 93, 100, 104, 105, 106, 117, 127, 137, 149, 158, 159, 168, 174, 179, 190, 194, 236, 247, 278] →
  n % 361 ∉ [9, 16, 18, 21, 23, 35, 40, 45, 47, 56, 62, 81, 97, 101, 117, 123, 142, 156, 157, 161, 165, 172, 192, 193, 208, 234, 245, 249, 250, 251, 265, 269, 275, 279, 294, 310, 320, 329, 333, 348] →
  n % 529 ∉ [22, 25, 27, 29, 30, 34, 44, 80, 98, 117, 125, 140, 145, 146, 148, 165, 168, 172, 192, 219, 232, 233, 243, 254, 259, 261, 279, 288, 305, 314, 320, 324, 330, 342, 372, 379, 388, 390, 393, 402, 420, 424, 430, 441, 479, 481, 512, 518] →
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k

lemma Z (a : ℕ) : cfLen a 0 = 0 := by simp [cfLen]

lemma cfLen_pos (a b : ℕ) (hb : 0 < b) : cfLen a b = cfLen b (a % b) + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
  simp [cfLen]

lemma S {a l : ℕ} (b1 r : ℕ) (hr : a % (b1 + 1) = r) (h : cfLen (b1 + 1) r = l) :
    cfLen a (b1 + 1) = l + 1 := by
  rw [cfLen_pos a (b1 + 1) (Nat.succ_pos b1), hr, h]

lemma prepend_eq (q : ℕ) (hq : 0 < q) {a b c l : ℕ}
    (h : 0 < b ∧ b < a ∧ Nat.gcd a b = 1 ∧ cfLen a b = l)
    (hc : q * a + b = c) :
    0 < a ∧ a < c ∧ Nat.gcd c a = 1 ∧ cfLen c a = l + 1 := by
  subst hc
  exact prepend q hq h

lemma ck (k r ls lq : ℕ) (hk : 1 ≤ k) (hcop : Nat.gcd r k = 1)
    (h1 : cfLen k (r % k) = ls) (h2 : cfLen (k ^ 2) (r ^ 2 % k ^ 2) = lq)
    (he : lq + 1 = 2 * (ls + 1)) (n : ℕ) (hn : k ≤ n) (hmod : n % k ^ 2 = r) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧ Nat.gcd n m = 1 ∧ cfLen (n ^ 2) (m ^ 2) = 2 * cfLen n m := by
  have hdvd : k ∣ k ^ 2 := ⟨k, by ring⟩
  have hmodk : r % k = n % k := by rw [← hmod]; exact Nat.mod_mod_of_dvd n hdvd
  have hgcd : Nat.gcd n k = 1 := by
    rw [Nat.gcd_comm, Nat.gcd_rec, ← hmodk, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hcop
  have hk2 : 0 < k ^ 2 := by nlinarith
  have hsqmod : n ^ 2 % k ^ 2 = r ^ 2 % k ^ 2 := by
    rw [sq n, sq r, Nat.mul_mod n n (k ^ 2), hmod]
  refine ⟨k, hk, hn, hgcd, ?_⟩
  rw [cfLen_pos (n ^ 2) (k ^ 2) hk2, cfLen_pos n k (by omega), hsqmod, ← hmodk, h1, h2]
  exact he

lemma solve_const_3 (n : ℕ) (hn : 3 ≤ n) (hmem : n % 9 ∈ [4]) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧ Nat.gcd n m = 1 ∧ cfLen (n ^ 2) (m ^ 2) = 2 * cfLen n m := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have h := hmem
  exact ck 3 4 1 3 (by decide) (by decide) (S 0 0 rfl (Z 1)) (S 6 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))) rfl n hn h

lemma solve_const_5 (n : ℕ) (hn : 5 ≤ n) (hmem : n % 25 ∈ [4, 11, 17]) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧ Nat.gcd n m = 1 ∧ cfLen (n ^ 2) (m ^ 2) = 2 * cfLen n m := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h
  · exact ck 5 4 2 5 (by decide) (by decide) (S 3 1 rfl (S 0 0 rfl (Z 1))) (S 15 9 rfl (S 8 7 rfl (S 6 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 5 11 1 3 (by decide) (by decide) (S 0 0 rfl (Z 1)) (S 20 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1)))) rfl n hn h
  · exact ck 5 17 2 5 (by decide) (by decide) (S 1 1 rfl (S 0 0 rfl (Z 1))) (S 13 11 rfl (S 10 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h

lemma solve_const_7 (n : ℕ) (hn : 7 ≤ n) (hmem : n % 49 ∈ [6, 9, 18, 22, 34]) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧ Nat.gcd n m = 1 ∧ cfLen (n ^ 2) (m ^ 2) = 2 * cfLen n m := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h
  · exact ck 7 6 2 5 (by decide) (by decide) (S 5 1 rfl (S 0 0 rfl (Z 1))) (S 35 13 rfl (S 12 10 rfl (S 9 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 7 9 2 5 (by decide) (by decide) (S 1 1 rfl (S 0 0 rfl (Z 1))) (S 31 17 rfl (S 16 15 rfl (S 14 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 7 18 3 7 (by decide) (by decide) (S 3 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))) (S 29 19 rfl (S 18 11 rfl (S 10 8 rfl (S 7 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 7 22 1 3 (by decide) (by decide) (S 0 0 rfl (Z 1)) (S 42 6 rfl (S 5 1 rfl (S 0 0 rfl (Z 1)))) rfl n hn h
  · exact ck 7 34 2 5 (by decide) (by decide) (S 5 1 rfl (S 0 0 rfl (Z 1))) (S 28 20 rfl (S 19 9 rfl (S 8 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h

lemma solve_const_9 (n : ℕ) (hn : 9 ≤ n) (hmem : n % 81 ∈ [8, 14, 17, 37, 52]) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧ Nat.gcd n m = 1 ∧ cfLen (n ^ 2) (m ^ 2) = 2 * cfLen n m := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h
  · exact ck 9 8 2 5 (by decide) (by decide) (S 7 1 rfl (S 0 0 rfl (Z 1))) (S 63 17 rfl (S 16 13 rfl (S 12 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 9 14 3 7 (by decide) (by decide) (S 4 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1)))) (S 33 13 rfl (S 12 8 rfl (S 7 5 rfl (S 4 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 9 17 2 5 (by decide) (by decide) (S 7 1 rfl (S 0 0 rfl (Z 1))) (S 45 35 rfl (S 34 11 rfl (S 10 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 9 37 1 3 (by decide) (by decide) (S 0 0 rfl (Z 1)) (S 72 8 rfl (S 7 1 rfl (S 0 0 rfl (Z 1)))) rfl n hn h
  · exact ck 9 52 3 7 (by decide) (by decide) (S 6 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))) (S 30 19 rfl (S 18 12 rfl (S 11 7 rfl (S 6 5 rfl (S 4 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h

lemma solve_const_11 (n : ℕ) (hn : 11 ≤ n) (hmem : n % 121 ∈ [10, 13, 16, 24, 56, 64, 68, 71, 87, 93, 101, 115]) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧ Nat.gcd n m = 1 ∧ cfLen (n ^ 2) (m ^ 2) = 2 * cfLen n m := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h
  · exact ck 11 10 2 5 (by decide) (by decide) (S 9 1 rfl (S 0 0 rfl (Z 1))) (S 99 21 rfl (S 20 16 rfl (S 15 5 rfl (S 4 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 11 13 2 5 (by decide) (by decide) (S 1 1 rfl (S 0 0 rfl (Z 1))) (S 47 25 rfl (S 24 23 rfl (S 22 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 11 16 2 5 (by decide) (by decide) (S 4 1 rfl (S 0 0 rfl (Z 1))) (S 13 9 rfl (S 8 5 rfl (S 4 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 11 24 2 5 (by decide) (by decide) (S 1 1 rfl (S 0 0 rfl (Z 1))) (S 91 29 rfl (S 28 5 rfl (S 4 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 11 56 1 3 (by decide) (by decide) (S 0 0 rfl (Z 1)) (S 110 10 rfl (S 9 1 rfl (S 0 0 rfl (Z 1)))) rfl n hn h
  · exact ck 11 64 3 7 (by decide) (by decide) (S 8 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))) (S 102 18 rfl (S 17 13 rfl (S 12 5 rfl (S 4 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 11 68 2 5 (by decide) (by decide) (S 1 1 rfl (S 0 0 rfl (Z 1))) (S 25 17 rfl (S 16 9 rfl (S 8 8 rfl (S 7 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 11 71 2 5 (by decide) (by decide) (S 4 1 rfl (S 0 0 rfl (Z 1))) (S 79 41 rfl (S 40 39 rfl (S 38 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 11 87 2 5 (by decide) (by decide) (S 9 1 rfl (S 0 0 rfl (Z 1))) (S 66 54 rfl (S 53 13 rfl (S 12 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 11 93 2 5 (by decide) (by decide) (S 4 1 rfl (S 0 0 rfl (Z 1))) (S 57 5 rfl (S 4 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 11 101 2 5 (by decide) (by decide) (S 1 1 rfl (S 0 0 rfl (Z 1))) (S 36 10 rfl (S 9 7 rfl (S 6 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 11 115 2 5 (by decide) (by decide) (S 4 1 rfl (S 0 0 rfl (Z 1))) (S 35 13 rfl (S 12 10 rfl (S 9 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h

lemma solve_const_13 (n : ℕ) (hn : 13 ≤ n) (hmem : n % 169 ∈ [4, 12, 16, 20, 25, 38, 41, 42, 56, 69, 76, 79, 80, 87, 94, 97, 103, 107, 110, 120, 141, 145, 147, 148, 160, 162]) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧ Nat.gcd n m = 1 ∧ cfLen (n ^ 2) (m ^ 2) = 2 * cfLen n m := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact ck 13 4 2 5 (by decide) (by decide) (S 3 1 rfl (S 0 0 rfl (Z 1))) (S 15 9 rfl (S 8 7 rfl (S 6 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 13 12 2 5 (by decide) (by decide) (S 11 1 rfl (S 0 0 rfl (Z 1))) (S 143 25 rfl (S 24 19 rfl (S 18 6 rfl (S 5 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 13 16 2 5 (by decide) (by decide) (S 2 1 rfl (S 0 0 rfl (Z 1))) (S 86 82 rfl (S 81 5 rfl (S 4 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 13 20 3 7 (by decide) (by decide) (S 6 6 rfl (S 5 1 rfl (S 0 0 rfl (Z 1)))) (S 61 45 rfl (S 44 17 rfl (S 16 11 rfl (S 10 6 rfl (S 5 5 rfl (S 4 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 13 25 2 5 (by decide) (by decide) (S 11 1 rfl (S 0 0 rfl (Z 1))) (S 117 51 rfl (S 50 16 rfl (S 15 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 13 38 2 5 (by decide) (by decide) (S 11 1 rfl (S 0 0 rfl (Z 1))) (S 91 77 rfl (S 76 15 rfl (S 14 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 13 41 2 5 (by decide) (by decide) (S 1 1 rfl (S 0 0 rfl (Z 1))) (S 159 9 rfl (S 8 7 rfl (S 6 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 13 42 2 5 (by decide) (by decide) (S 2 1 rfl (S 0 0 rfl (Z 1))) (S 73 21 rfl (S 20 11 rfl (S 10 10 rfl (S 9 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 13 56 2 5 (by decide) (by decide) (S 3 1 rfl (S 0 0 rfl (Z 1))) (S 93 75 rfl (S 74 19 rfl (S 18 18 rfl (S 17 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 13 69 2 5 (by decide) (by decide) (S 3 1 rfl (S 0 0 rfl (Z 1))) (S 28 24 rfl (S 23 5 rfl (S 4 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 13 76 3 7 (by decide) (by decide) (S 10 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))) (S 29 19 rfl (S 18 11 rfl (S 10 8 rfl (S 7 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 13 79 1 3 (by decide) (by decide) (S 0 0 rfl (Z 1)) (S 156 12 rfl (S 11 1 rfl (S 0 0 rfl (Z 1)))) rfl n hn h
  · exact ck 13 80 2 5 (by decide) (by decide) (S 1 1 rfl (S 0 0 rfl (Z 1))) (S 146 22 rfl (S 21 15 rfl (S 14 7 rfl (S 6 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 13 87 3 7 (by decide) (by decide) (S 8 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1)))) (S 132 36 rfl (S 35 25 rfl (S 24 11 rfl (S 10 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 13 94 2 5 (by decide) (by decide) (S 2 1 rfl (S 0 0 rfl (Z 1))) (S 47 25 rfl (S 24 23 rfl (S 22 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 13 97 2 5 (by decide) (by decide) (S 5 1 rfl (S 0 0 rfl (Z 1))) (S 113 55 rfl (S 54 4 rfl (S 3 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 13 103 2 5 (by decide) (by decide) (S 11 1 rfl (S 0 0 rfl (Z 1))) (S 130 38 rfl (S 37 17 rfl (S 16 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 13 107 2 5 (by decide) (by decide) (S 2 1 rfl (S 0 0 rfl (Z 1))) (S 125 43 rfl (S 42 40 rfl (S 39 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 13 110 2 5 (by decide) (by decide) (S 5 1 rfl (S 0 0 rfl (Z 1))) (S 100 68 rfl (S 67 33 rfl (S 32 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 13 120 2 5 (by decide) (by decide) (S 2 1 rfl (S 0 0 rfl (Z 1))) (S 34 29 rfl (S 28 6 rfl (S 5 5 rfl (S 4 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 13 141 3 7 (by decide) (by decide) (S 10 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))) (S 107 61 rfl (S 60 47 rfl (S 46 14 rfl (S 13 5 rfl (S 4 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 13 145 2 5 (by decide) (by decide) (S 1 1 rfl (S 0 0 rfl (Z 1))) (S 68 31 rfl (S 30 7 rfl (S 6 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 13 147 2 5 (by decide) (by decide) (S 3 1 rfl (S 0 0 rfl (Z 1))) (S 145 23 rfl (S 22 8 rfl (S 7 7 rfl (S 6 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 13 148 4 9 (by decide) (by decide) (S 4 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1))))) (S 102 66 rfl (S 65 37 rfl (S 36 29 rfl (S 28 8 rfl (S 7 5 rfl (S 4 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))))) rfl n hn h
  · exact ck 13 160 2 5 (by decide) (by decide) (S 3 1 rfl (S 0 0 rfl (Z 1))) (S 80 7 rfl (S 6 4 rfl (S 3 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 13 162 2 5 (by decide) (by decide) (S 5 1 rfl (S 0 0 rfl (Z 1))) (S 48 22 rfl (S 21 5 rfl (S 4 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h

lemma solve_const_17 (n : ℕ) (hn : 17 ≤ n) (hmem : n % 289 ∈ [8, 13, 16, 20, 21, 25, 32, 33, 36, 47, 58, 67, 73, 75, 81, 93, 100, 104, 105, 106, 117, 127, 137, 149, 158, 159, 168, 174, 179, 190, 194, 236, 247, 278]) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧ Nat.gcd n m = 1 ∧ cfLen (n ^ 2) (m ^ 2) = 2 * cfLen n m := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact ck 17 8 2 5 (by decide) (by decide) (S 7 1 rfl (S 0 0 rfl (Z 1))) (S 63 33 rfl (S 32 31 rfl (S 30 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 17 13 3 7 (by decide) (by decide) (S 12 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1)))) (S 168 120 rfl (S 119 49 rfl (S 48 22 rfl (S 21 5 rfl (S 4 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 17 16 2 5 (by decide) (by decide) (S 15 1 rfl (S 0 0 rfl (Z 1))) (S 255 33 rfl (S 32 25 rfl (S 24 8 rfl (S 7 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 17 20 3 7 (by decide) (by decide) (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))) (S 110 67 rfl (S 66 44 rfl (S 43 23 rfl (S 22 21 rfl (S 20 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 17 21 2 5 (by decide) (by decide) (S 3 1 rfl (S 0 0 rfl (Z 1))) (S 151 137 rfl (S 136 15 rfl (S 14 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 17 25 2 5 (by decide) (by decide) (S 7 1 rfl (S 0 0 rfl (Z 1))) (S 46 7 rfl (S 6 5 rfl (S 4 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 17 32 3 7 (by decide) (by decide) (S 14 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))) (S 156 132 rfl (S 131 25 rfl (S 24 7 rfl (S 6 4 rfl (S 3 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 17 33 2 5 (by decide) (by decide) (S 15 1 rfl (S 0 0 rfl (Z 1))) (S 221 67 rfl (S 66 21 rfl (S 20 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 17 36 2 5 (by decide) (by decide) (S 1 1 rfl (S 0 0 rfl (Z 1))) (S 139 9 rfl (S 8 5 rfl (S 4 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 17 47 3 7 (by decide) (by decide) (S 12 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1)))) (S 185 103 rfl (S 102 83 rfl (S 82 20 rfl (S 19 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 17 58 3 7 (by decide) (by decide) (S 6 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))) (S 184 104 rfl (S 103 81 rfl (S 80 23 rfl (S 22 12 rfl (S 11 11 rfl (S 10 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 17 67 2 5 (by decide) (by decide) (S 15 1 rfl (S 0 0 rfl (Z 1))) (S 153 135 rfl (S 134 19 rfl (S 18 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 17 73 3 7 (by decide) (by decide) (S 4 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))) (S 126 35 rfl (S 34 22 rfl (S 21 13 rfl (S 12 9 rfl (S 8 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 17 75 3 7 (by decide) (by decide) (S 6 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))) (S 133 21 rfl (S 20 8 rfl (S 7 5 rfl (S 4 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 17 81 3 7 (by decide) (by decide) (S 12 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1)))) (S 202 86 rfl (S 85 31 rfl (S 30 24 rfl (S 23 7 rfl (S 6 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 17 93 2 5 (by decide) (by decide) (S 7 1 rfl (S 0 0 rfl (Z 1))) (S 267 21 rfl (S 20 16 rfl (S 15 5 rfl (S 4 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 17 100 3 7 (by decide) (by decide) (S 14 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))) (S 173 115 rfl (S 114 59 rfl (S 58 56 rfl (S 55 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 17 104 2 5 (by decide) (by decide) (S 1 1 rfl (S 0 0 rfl (Z 1))) (S 122 43 rfl (S 42 37 rfl (S 36 6 rfl (S 5 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 17 105 3 7 (by decide) (by decide) (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))) (S 42 31 rfl (S 30 12 rfl (S 11 7 rfl (S 6 5 rfl (S 4 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 17 106 2 5 (by decide) (by decide) (S 3 1 rfl (S 0 0 rfl (Z 1))) (S 253 35 rfl (S 34 9 rfl (S 8 8 rfl (S 7 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 17 117 3 7 (by decide) (by decide) (S 14 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))) (S 105 77 rfl (S 76 29 rfl (S 28 19 rfl (S 18 10 rfl (S 9 9 rfl (S 8 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 17 127 2 5 (by decide) (by decide) (S 7 1 rfl (S 0 0 rfl (Z 1))) (S 233 55 rfl (S 54 14 rfl (S 13 13 rfl (S 12 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 17 137 1 3 (by decide) (by decide) (S 0 0 rfl (Z 1)) (S 272 16 rfl (S 15 1 rfl (S 0 0 rfl (Z 1)))) rfl n hn h
  · exact ck 17 149 3 7 (by decide) (by decide) (S 12 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1)))) (S 236 52 rfl (S 51 29 rfl (S 28 23 rfl (S 22 6 rfl (S 5 5 rfl (S 4 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 17 158 3 7 (by decide) (by decide) (S 4 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))) (S 109 69 rfl (S 68 41 rfl (S 40 28 rfl (S 27 13 rfl (S 12 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 17 159 3 7 (by decide) (by decide) (S 5 5 rfl (S 4 1 rfl (S 0 0 rfl (Z 1)))) (S 137 13 rfl (S 12 8 rfl (S 7 5 rfl (S 4 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 17 168 3 7 (by decide) (by decide) (S 14 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))) (S 190 98 rfl (S 97 93 rfl (S 92 5 rfl (S 4 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 17 174 2 5 (by decide) (by decide) (S 3 1 rfl (S 0 0 rfl (Z 1))) (S 219 69 rfl (S 68 13 rfl (S 12 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 17 179 3 7 (by decide) (by decide) (S 8 8 rfl (S 7 1 rfl (S 0 0 rfl (Z 1)))) (S 250 38 rfl (S 37 23 rfl (S 22 15 rfl (S 14 8 rfl (S 7 7 rfl (S 6 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 17 190 3 7 (by decide) (by decide) (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))) (S 263 25 rfl (S 24 14 rfl (S 13 11 rfl (S 10 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 17 194 3 7 (by decide) (by decide) (S 6 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))) (S 65 25 rfl (S 24 16 rfl (S 15 9 rfl (S 8 7 rfl (S 6 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 17 236 3 7 (by decide) (by decide) (S 14 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))) (S 207 81 rfl (S 80 46 rfl (S 45 35 rfl (S 34 11 rfl (S 10 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 17 247 3 7 (by decide) (by decide) (S 8 8 rfl (S 7 1 rfl (S 0 0 rfl (Z 1)))) (S 29 19 rfl (S 18 11 rfl (S 10 8 rfl (S 7 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 17 278 3 7 (by decide) (by decide) (S 5 5 rfl (S 4 1 rfl (S 0 0 rfl (Z 1)))) (S 120 47 rfl (S 46 27 rfl (S 26 20 rfl (S 19 7 rfl (S 6 6 rfl (S 5 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h

lemma solve_const_19 (n : ℕ) (hn : 19 ≤ n) (hmem : n % 361 ∈ [9, 16, 18, 21, 23, 35, 40, 45, 47, 56, 62, 81, 97, 101, 117, 123, 142, 156, 157, 161, 165, 172, 192, 193, 208, 234, 245, 249, 250, 251, 265, 269, 275, 279, 294, 310, 320, 329, 333, 348]) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧ Nat.gcd n m = 1 ∧ cfLen (n ^ 2) (m ^ 2) = 2 * cfLen n m := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact ck 19 9 2 5 (by decide) (by decide) (S 8 1 rfl (S 0 0 rfl (Z 1))) (S 80 37 rfl (S 36 7 rfl (S 6 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 19 16 3 7 (by decide) (by decide) (S 15 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))) (S 255 105 rfl (S 104 46 rfl (S 45 13 rfl (S 12 7 rfl (S 6 6 rfl (S 5 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 19 18 2 5 (by decide) (by decide) (S 17 1 rfl (S 0 0 rfl (Z 1))) (S 323 37 rfl (S 36 28 rfl (S 27 9 rfl (S 8 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 19 21 2 5 (by decide) (by decide) (S 1 1 rfl (S 0 0 rfl (Z 1))) (S 79 41 rfl (S 40 39 rfl (S 38 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 19 23 3 7 (by decide) (by decide) (S 3 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))) (S 167 25 rfl (S 24 18 rfl (S 17 7 rfl (S 6 4 rfl (S 3 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 19 35 3 7 (by decide) (by decide) (S 15 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))) (S 141 77 rfl (S 76 65 rfl (S 64 12 rfl (S 11 5 rfl (S 4 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 19 40 2 5 (by decide) (by decide) (S 1 1 rfl (S 0 0 rfl (Z 1))) (S 155 49 rfl (S 48 9 rfl (S 8 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 19 45 4 9 (by decide) (by decide) (S 6 5 rfl (S 4 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1))))) (S 219 141 rfl (S 140 79 rfl (S 78 62 rfl (S 61 17 rfl (S 16 11 rfl (S 10 6 rfl (S 5 5 rfl (S 4 1 rfl (S 0 0 rfl (Z 1)))))))))) rfl n hn h
  · exact ck 19 47 2 5 (by decide) (by decide) (S 8 1 rfl (S 0 0 rfl (Z 1))) (S 42 17 rfl (S 16 9 rfl (S 8 8 rfl (S 7 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 19 56 2 5 (by decide) (by decide) (S 17 1 rfl (S 0 0 rfl (Z 1))) (S 247 113 rfl (S 112 22 rfl (S 21 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 19 62 3 7 (by decide) (by decide) (S 4 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1)))) (S 233 127 rfl (S 126 107 rfl (S 106 20 rfl (S 19 7 rfl (S 6 6 rfl (S 5 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 19 81 3 7 (by decide) (by decide) (S 4 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1)))) (S 62 46 rfl (S 45 17 rfl (S 16 12 rfl (S 11 5 rfl (S 4 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 19 97 2 5 (by decide) (by decide) (S 1 1 rfl (S 0 0 rfl (Z 1))) (S 22 16 rfl (S 15 7 rfl (S 6 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 19 101 2 5 (by decide) (by decide) (S 5 1 rfl (S 0 0 rfl (Z 1))) (S 92 82 rfl (S 81 11 rfl (S 10 5 rfl (S 4 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 19 117 2 5 (by decide) (by decide) (S 2 1 rfl (S 0 0 rfl (Z 1))) (S 331 29 rfl (S 28 13 rfl (S 12 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 19 123 2 5 (by decide) (by decide) (S 8 1 rfl (S 0 0 rfl (Z 1))) (S 327 33 rfl (S 32 31 rfl (S 30 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 19 142 2 5 (by decide) (by decide) (S 8 1 rfl (S 0 0 rfl (Z 1))) (S 308 52 rfl (S 51 49 rfl (S 48 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 19 156 3 7 (by decide) (by decide) (S 3 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))) (S 148 63 rfl (S 62 23 rfl (S 22 17 rfl (S 16 6 rfl (S 5 5 rfl (S 4 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 19 157 3 7 (by decide) (by decide) (S 4 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1)))) (S 100 58 rfl (S 57 43 rfl (S 42 15 rfl (S 14 13 rfl (S 12 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 19 161 2 5 (by decide) (by decide) (S 8 1 rfl (S 0 0 rfl (Z 1))) (S 289 71 rfl (S 70 6 rfl (S 5 5 rfl (S 4 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 19 165 3 7 (by decide) (by decide) (S 12 6 rfl (S 5 1 rfl (S 0 0 rfl (Z 1)))) (S 149 61 rfl (S 60 28 rfl (S 27 5 rfl (S 4 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 19 172 1 3 (by decide) (by decide) (S 0 0 rfl (Z 1)) (S 342 18 rfl (S 17 1 rfl (S 0 0 rfl (Z 1)))) rfl n hn h
  · exact ck 19 192 2 5 (by decide) (by decide) (S 1 1 rfl (S 0 0 rfl (Z 1))) (S 41 25 rfl (S 24 17 rfl (S 16 8 rfl (S 7 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 19 193 2 5 (by decide) (by decide) (S 2 1 rfl (S 0 0 rfl (Z 1))) (S 65 31 rfl (S 30 4 rfl (S 3 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 19 208 2 5 (by decide) (by decide) (S 17 1 rfl (S 0 0 rfl (Z 1))) (S 304 56 rfl (S 55 25 rfl (S 24 6 rfl (S 5 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 19 234 2 5 (by decide) (by decide) (S 5 1 rfl (S 0 0 rfl (Z 1))) (S 244 116 rfl (S 115 13 rfl (S 12 12 rfl (S 11 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 19 245 3 7 (by decide) (by decide) (S 16 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))) (S 98 64 rfl (S 63 35 rfl (S 34 29 rfl (S 28 6 rfl (S 5 5 rfl (S 4 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 19 249 2 5 (by decide) (by decide) (S 1 1 rfl (S 0 0 rfl (Z 1))) (S 269 91 rfl (S 90 88 rfl (S 87 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 19 250 2 5 (by decide) (by decide) (S 2 1 rfl (S 0 0 rfl (Z 1))) (S 46 32 rfl (S 31 15 rfl (S 14 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 19 251 3 7 (by decide) (by decide) (S 3 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))) (S 186 174 rfl (S 173 13 rfl (S 12 5 rfl (S 4 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 19 265 2 5 (by decide) (by decide) (S 17 1 rfl (S 0 0 rfl (Z 1))) (S 190 170 rfl (S 169 21 rfl (S 20 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 19 269 2 5 (by decide) (by decide) (S 2 1 rfl (S 0 0 rfl (Z 1))) (S 160 39 rfl (S 38 5 rfl (S 4 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 19 275 2 5 (by decide) (by decide) (S 8 1 rfl (S 0 0 rfl (Z 1))) (S 175 9 rfl (S 8 5 rfl (S 4 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 19 279 3 7 (by decide) (by decide) (S 12 6 rfl (S 5 1 rfl (S 0 0 rfl (Z 1)))) (S 225 135 rfl (S 134 91 rfl (S 90 44 rfl (S 43 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 19 294 2 5 (by decide) (by decide) (S 8 1 rfl (S 0 0 rfl (Z 1))) (S 156 47 rfl (S 46 16 rfl (S 15 15 rfl (S 14 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 19 310 2 5 (by decide) (by decide) (S 5 1 rfl (S 0 0 rfl (Z 1))) (S 73 65 rfl (S 64 9 rfl (S 8 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 19 320 3 7 (by decide) (by decide) (S 15 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))) (S 236 124 rfl (S 123 113 rfl (S 112 11 rfl (S 10 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 19 329 2 5 (by decide) (by decide) (S 5 1 rfl (S 0 0 rfl (Z 1))) (S 301 59 rfl (S 58 7 rfl (S 6 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 19 333 3 7 (by decide) (by decide) (S 9 9 rfl (S 8 1 rfl (S 0 0 rfl (Z 1)))) (S 61 51 rfl (S 50 11 rfl (S 10 7 rfl (S 6 4 rfl (S 3 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 19 348 2 5 (by decide) (by decide) (S 5 1 rfl (S 0 0 rfl (Z 1))) (S 168 23 rfl (S 22 8 rfl (S 7 7 rfl (S 6 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h

lemma solve_const_23 (n : ℕ) (hn : 23 ≤ n) (hmem : n % 529 ∈ [22, 25, 27, 29, 30, 34, 44, 80, 98, 117, 125, 140, 145, 146, 148, 165, 168, 172, 192, 219, 232, 233, 243, 254, 259, 261, 279, 288, 305, 314, 320, 324, 330, 342, 372, 379, 388, 390, 393, 402, 420, 424, 430, 441, 479, 481, 512, 518]) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧ Nat.gcd n m = 1 ∧ cfLen (n ^ 2) (m ^ 2) = 2 * cfLen n m := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact ck 23 22 2 5 (by decide) (by decide) (S 21 1 rfl (S 0 0 rfl (Z 1))) (S 483 45 rfl (S 44 34 rfl (S 33 11 rfl (S 10 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 23 25 2 5 (by decide) (by decide) (S 1 1 rfl (S 0 0 rfl (Z 1))) (S 95 49 rfl (S 48 47 rfl (S 46 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 23 27 3 7 (by decide) (by decide) (S 3 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))) (S 199 129 rfl (S 128 71 rfl (S 70 58 rfl (S 57 13 rfl (S 12 6 rfl (S 5 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 23 29 3 7 (by decide) (by decide) (S 5 5 rfl (S 4 1 rfl (S 0 0 rfl (Z 1)))) (S 311 217 rfl (S 216 95 rfl (S 94 27 rfl (S 26 14 rfl (S 13 13 rfl (S 12 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 23 30 3 7 (by decide) (by decide) (S 6 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))) (S 370 158 rfl (S 157 55 rfl (S 54 48 rfl (S 47 7 rfl (S 6 6 rfl (S 5 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 23 34 2 5 (by decide) (by decide) (S 10 1 rfl (S 0 0 rfl (Z 1))) (S 97 39 rfl (S 38 20 rfl (S 19 19 rfl (S 18 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 23 44 3 7 (by decide) (by decide) (S 20 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))) (S 348 180 rfl (S 179 169 rfl (S 168 11 rfl (S 10 4 rfl (S 3 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 23 80 2 5 (by decide) (by decide) (S 10 1 rfl (S 0 0 rfl (Z 1))) (S 51 9 rfl (S 8 7 rfl (S 6 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 23 98 3 7 (by decide) (by decide) (S 5 5 rfl (S 4 1 rfl (S 0 0 rfl (Z 1)))) (S 81 37 rfl (S 36 8 rfl (S 7 5 rfl (S 4 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 23 117 2 5 (by decide) (by decide) (S 1 1 rfl (S 0 0 rfl (Z 1))) (S 463 65 rfl (S 64 9 rfl (S 8 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 23 125 3 7 (by decide) (by decide) (S 9 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))) (S 283 245 rfl (S 244 39 rfl (S 38 11 rfl (S 10 6 rfl (S 5 5 rfl (S 4 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 23 140 2 5 (by decide) (by decide) (S 1 1 rfl (S 0 0 rfl (Z 1))) (S 26 16 rfl (S 15 11 rfl (S 10 5 rfl (S 4 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 23 145 3 7 (by decide) (by decide) (S 6 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))) (S 393 135 rfl (S 134 124 rfl (S 123 11 rfl (S 10 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 23 146 3 7 (by decide) (by decide) (S 7 7 rfl (S 6 1 rfl (S 0 0 rfl (Z 1)))) (S 155 61 rfl (S 60 34 rfl (S 33 27 rfl (S 26 7 rfl (S 6 6 rfl (S 5 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 23 148 3 7 (by decide) (by decide) (S 9 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))) (S 214 99 rfl (S 98 17 rfl (S 16 14 rfl (S 13 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 23 165 3 7 (by decide) (by decide) (S 3 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))) (S 245 37 rfl (S 36 24 rfl (S 23 13 rfl (S 12 11 rfl (S 10 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 23 168 3 7 (by decide) (by decide) (S 6 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))) (S 186 155 rfl (S 154 32 rfl (S 31 27 rfl (S 26 5 rfl (S 4 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 23 172 2 5 (by decide) (by decide) (S 10 1 rfl (S 0 0 rfl (Z 1))) (S 488 40 rfl (S 39 9 rfl (S 8 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 23 192 3 7 (by decide) (by decide) (S 7 7 rfl (S 6 1 rfl (S 0 0 rfl (Z 1)))) (S 362 166 rfl (S 165 31 rfl (S 30 11 rfl (S 10 9 rfl (S 8 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 23 219 3 7 (by decide) (by decide) (S 11 11 rfl (S 10 1 rfl (S 0 0 rfl (Z 1)))) (S 350 178 rfl (S 177 173 rfl (S 172 5 rfl (S 4 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 23 232 2 5 (by decide) (by decide) (S 1 1 rfl (S 0 0 rfl (Z 1))) (S 394 134 rfl (S 133 127 rfl (S 126 7 rfl (S 6 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 23 233 3 7 (by decide) (by decide) (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))) (S 330 198 rfl (S 197 133 rfl (S 132 65 rfl (S 64 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 23 243 4 9 (by decide) (by decide) (S 12 10 rfl (S 9 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1))))) (S 329 199 rfl (S 198 131 rfl (S 130 68 rfl (S 67 63 rfl (S 62 5 rfl (S 4 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))))) rfl n hn h
  · exact ck 23 254 1 3 (by decide) (by decide) (S 0 0 rfl (Z 1)) (S 506 22 rfl (S 21 1 rfl (S 0 0 rfl (Z 1)))) rfl n hn h
  · exact ck 23 259 3 7 (by decide) (by decide) (S 5 5 rfl (S 4 1 rfl (S 0 0 rfl (Z 1)))) (S 426 102 rfl (S 101 19 rfl (S 18 7 rfl (S 6 5 rfl (S 4 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 23 261 3 7 (by decide) (by decide) (S 7 7 rfl (S 6 1 rfl (S 0 0 rfl (Z 1)))) (S 408 120 rfl (S 119 49 rfl (S 48 22 rfl (S 21 5 rfl (S 4 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 23 279 3 7 (by decide) (by decide) (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))) (S 77 61 rfl (S 60 17 rfl (S 16 10 rfl (S 9 7 rfl (S 6 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 23 288 3 7 (by decide) (by decide) (S 11 11 rfl (S 10 1 rfl (S 0 0 rfl (Z 1)))) (S 419 109 rfl (S 108 93 rfl (S 92 16 rfl (S 15 13 rfl (S 12 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 23 305 3 7 (by decide) (by decide) (S 5 5 rfl (S 4 1 rfl (S 0 0 rfl (Z 1)))) (S 449 79 rfl (S 78 55 rfl (S 54 24 rfl (S 23 7 rfl (S 6 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 23 314 4 9 (by decide) (by decide) (S 14 8 rfl (S 7 7 rfl (S 6 1 rfl (S 0 0 rfl (Z 1))))) (S 201 125 rfl (S 124 77 rfl (S 76 48 rfl (S 47 29 rfl (S 28 19 rfl (S 18 10 rfl (S 9 9 rfl (S 8 1 rfl (S 0 0 rfl (Z 1)))))))))) rfl n hn h
  · exact ck 23 320 3 7 (by decide) (by decide) (S 20 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))) (S 302 226 rfl (S 225 77 rfl (S 76 72 rfl (S 71 5 rfl (S 4 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 23 324 2 5 (by decide) (by decide) (S 1 1 rfl (S 0 0 rfl (Z 1))) (S 233 61 rfl (S 60 51 rfl (S 50 10 rfl (S 9 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 23 330 3 7 (by decide) (by decide) (S 7 7 rfl (S 6 1 rfl (S 0 0 rfl (Z 1)))) (S 454 74 rfl (S 73 11 rfl (S 10 8 rfl (S 7 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 23 342 4 9 (by decide) (by decide) (S 19 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1))))) (S 54 34 rfl (S 33 21 rfl (S 20 13 rfl (S 12 8 rfl (S 7 5 rfl (S 4 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))))) rfl n hn h
  · exact ck 23 372 3 7 (by decide) (by decide) (S 3 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))) (S 314 214 rfl (S 213 101 rfl (S 100 12 rfl (S 11 5 rfl (S 4 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 23 379 2 5 (by decide) (by decide) (S 10 1 rfl (S 0 0 rfl (Z 1))) (S 281 247 rfl (S 246 35 rfl (S 34 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 23 388 4 9 (by decide) (by decide) (S 19 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1))))) (S 307 221 rfl (S 220 87 rfl (S 86 47 rfl (S 46 40 rfl (S 39 7 rfl (S 6 5 rfl (S 4 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))))) rfl n hn h
  · exact ck 23 390 2 5 (by decide) (by decide) (S 21 1 rfl (S 0 0 rfl (Z 1))) (S 276 252 rfl (S 251 25 rfl (S 24 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 23 393 2 5 (by decide) (by decide) (S 1 1 rfl (S 0 0 rfl (Z 1))) (S 509 19 rfl (S 18 16 rfl (S 15 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 23 402 2 5 (by decide) (by decide) (S 10 1 rfl (S 0 0 rfl (Z 1))) (S 258 11 rfl (S 10 6 rfl (S 5 5 rfl (S 4 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 23 420 3 7 (by decide) (by decide) (S 5 5 rfl (S 4 1 rfl (S 0 0 rfl (Z 1)))) (S 242 43 rfl (S 42 28 rfl (S 27 15 rfl (S 14 13 rfl (S 12 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 23 424 3 7 (by decide) (by decide) (S 9 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))) (S 444 84 rfl (S 83 25 rfl (S 24 9 rfl (S 8 7 rfl (S 6 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 23 430 4 9 (by decide) (by decide) (S 15 7 rfl (S 6 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1))))) (S 278 250 rfl (S 249 29 rfl (S 28 18 rfl (S 17 11 rfl (S 10 7 rfl (S 6 4 rfl (S 3 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))))))))) rfl n hn h
  · exact ck 23 441 3 7 (by decide) (by decide) (S 3 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))) (S 337 191 rfl (S 190 147 rfl (S 146 44 rfl (S 43 15 rfl (S 14 14 rfl (S 13 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 23 479 4 9 (by decide) (by decide) (S 18 4 rfl (S 3 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1))))) (S 383 145 rfl (S 144 94 rfl (S 93 51 rfl (S 50 43 rfl (S 42 8 rfl (S 7 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))))) rfl n hn h
  · exact ck 23 481 3 7 (by decide) (by decide) (S 20 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))) (S 187 153 rfl (S 152 35 rfl (S 34 13 rfl (S 12 9 rfl (S 8 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 23 512 3 7 (by decide) (by decide) (S 5 5 rfl (S 4 1 rfl (S 0 0 rfl (Z 1)))) (S 288 240 rfl (S 239 49 rfl (S 48 44 rfl (S 43 5 rfl (S 4 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 23 518 3 7 (by decide) (by decide) (S 11 11 rfl (S 10 1 rfl (S 0 0 rfl (Z 1)))) (S 120 45 rfl (S 44 31 rfl (S 30 14 rfl (S 13 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h

lemma solve_const_25 (n : ℕ) (hn : 25 ≤ n) (hmem : n % 625 ∈ [6, 12, 22, 24, 28, 32, 34, 47, 48, 49, 52, 72, 74, 77, 97, 99, 147, 149, 152, 169, 177, 194, 207, 212, 219, 221, 234, 246, 248, 258, 301, 321, 349, 362, 374, 381, 388, 396, 419, 433, 444, 452, 477, 482, 487, 496, 512, 547, 552, 558, 587, 594, 596]) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧ Nat.gcd n m = 1 ∧ cfLen (n ^ 2) (m ^ 2) = 2 * cfLen n m := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact ck 25 6 2 5 (by decide) (by decide) (S 5 1 rfl (S 0 0 rfl (Z 1))) (S 35 13 rfl (S 12 10 rfl (S 9 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 25 12 2 5 (by decide) (by decide) (S 11 1 rfl (S 0 0 rfl (Z 1))) (S 143 49 rfl (S 48 46 rfl (S 45 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 25 22 3 7 (by decide) (by decide) (S 21 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))) (S 483 141 rfl (S 140 61 rfl (S 60 19 rfl (S 18 4 rfl (S 3 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 25 24 2 5 (by decide) (by decide) (S 23 1 rfl (S 0 0 rfl (Z 1))) (S 575 49 rfl (S 48 37 rfl (S 36 12 rfl (S 11 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 25 28 2 5 (by decide) (by decide) (S 2 1 rfl (S 0 0 rfl (Z 1))) (S 158 148 rfl (S 147 11 rfl (S 10 5 rfl (S 4 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 25 32 4 9 (by decide) (by decide) (S 6 4 rfl (S 3 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1))))) (S 398 226 rfl (S 225 173 rfl (S 172 53 rfl (S 52 14 rfl (S 13 11 rfl (S 10 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))))) rfl n hn h
  · exact ck 25 34 4 9 (by decide) (by decide) (S 8 7 rfl (S 6 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1))))) (S 530 94 rfl (S 93 61 rfl (S 60 33 rfl (S 32 28 rfl (S 27 5 rfl (S 4 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))))) rfl n hn h
  · exact ck 25 47 3 7 (by decide) (by decide) (S 21 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))) (S 333 291 rfl (S 290 43 rfl (S 42 33 rfl (S 32 10 rfl (S 9 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 25 48 3 7 (by decide) (by decide) (S 22 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))) (S 428 196 rfl (S 195 37 rfl (S 36 11 rfl (S 10 4 rfl (S 3 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 25 49 2 5 (by decide) (by decide) (S 23 1 rfl (S 0 0 rfl (Z 1))) (S 525 99 rfl (S 98 31 rfl (S 30 6 rfl (S 5 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 25 52 2 5 (by decide) (by decide) (S 1 1 rfl (S 0 0 rfl (Z 1))) (S 203 13 rfl (S 12 9 rfl (S 8 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 25 72 3 7 (by decide) (by decide) (S 21 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))) (S 183 73 rfl (S 72 38 rfl (S 37 35 rfl (S 34 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 25 74 2 5 (by decide) (by decide) (S 23 1 rfl (S 0 0 rfl (Z 1))) (S 475 149 rfl (S 148 29 rfl (S 28 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 25 77 2 5 (by decide) (by decide) (S 1 1 rfl (S 0 0 rfl (Z 1))) (S 303 17 rfl (S 16 15 rfl (S 14 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 25 97 3 7 (by decide) (by decide) (S 21 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))) (S 33 13 rfl (S 12 8 rfl (S 7 5 rfl (S 4 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 25 99 2 5 (by decide) (by decide) (S 23 1 rfl (S 0 0 rfl (Z 1))) (S 425 199 rfl (S 198 28 rfl (S 27 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 25 147 3 7 (by decide) (by decide) (S 21 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))) (S 358 266 rfl (S 265 93 rfl (S 92 80 rfl (S 79 13 rfl (S 12 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 25 149 2 5 (by decide) (by decide) (S 23 1 rfl (S 0 0 rfl (Z 1))) (S 325 299 rfl (S 298 27 rfl (S 26 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 25 152 2 5 (by decide) (by decide) (S 1 1 rfl (S 0 0 rfl (Z 1))) (S 603 21 rfl (S 20 16 rfl (S 15 5 rfl (S 4 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 25 169 3 7 (by decide) (by decide) (S 18 6 rfl (S 5 1 rfl (S 0 0 rfl (Z 1)))) (S 435 189 rfl (S 188 58 rfl (S 57 15 rfl (S 14 13 rfl (S 12 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 25 177 2 5 (by decide) (by decide) (S 1 1 rfl (S 0 0 rfl (Z 1))) (S 78 72 rfl (S 71 7 rfl (S 6 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 25 194 3 7 (by decide) (by decide) (S 18 6 rfl (S 5 1 rfl (S 0 0 rfl (Z 1)))) (S 135 81 rfl (S 80 55 rfl (S 54 26 rfl (S 25 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 25 207 4 9 (by decide) (by decide) (S 6 4 rfl (S 3 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1))))) (S 348 276 rfl (S 275 73 rfl (S 72 57 rfl (S 56 16 rfl (S 15 9 rfl (S 8 7 rfl (S 6 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))))) rfl n hn h
  · exact ck 25 212 2 5 (by decide) (by decide) (S 11 1 rfl (S 0 0 rfl (Z 1))) (S 568 56 rfl (S 55 9 rfl (S 8 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 25 219 3 7 (by decide) (by decide) (S 18 6 rfl (S 5 1 rfl (S 0 0 rfl (Z 1)))) (S 460 164 rfl (S 163 133 rfl (S 132 31 rfl (S 30 9 rfl (S 8 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 25 221 3 7 (by decide) (by decide) (S 20 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1)))) (S 90 79 rfl (S 78 12 rfl (S 11 7 rfl (S 6 5 rfl (S 4 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 25 234 4 9 (by decide) (by decide) (S 8 7 rfl (S 6 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1))))) (S 380 244 rfl (S 243 137 rfl (S 136 107 rfl (S 106 30 rfl (S 29 17 rfl (S 16 13 rfl (S 12 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1)))))))))) rfl n hn h
  · exact ck 25 246 3 7 (by decide) (by decide) (S 20 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1)))) (S 515 109 rfl (S 108 80 rfl (S 79 29 rfl (S 28 22 rfl (S 21 7 rfl (S 6 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 25 248 3 7 (by decide) (by decide) (S 22 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))) (S 253 117 rfl (S 116 20 rfl (S 19 17 rfl (S 16 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 25 258 2 5 (by decide) (by decide) (S 7 1 rfl (S 0 0 rfl (Z 1))) (S 313 311 rfl (S 310 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 25 301 1 3 (by decide) (by decide) (S 0 0 rfl (Z 1)) (S 600 24 rfl (S 23 1 rfl (S 0 0 rfl (Z 1)))) rfl n hn h
  · exact ck 25 321 3 7 (by decide) (by decide) (S 20 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1)))) (S 540 84 rfl (S 83 37 rfl (S 36 10 rfl (S 9 7 rfl (S 6 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 25 349 2 5 (by decide) (by decide) (S 23 1 rfl (S 0 0 rfl (Z 1))) (S 550 74 rfl (S 73 33 rfl (S 32 8 rfl (S 7 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 25 362 2 5 (by decide) (by decide) (S 11 1 rfl (S 0 0 rfl (Z 1))) (S 418 206 rfl (S 205 7 rfl (S 6 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 25 374 2 5 (by decide) (by decide) (S 23 1 rfl (S 0 0 rfl (Z 1))) (S 500 124 rfl (S 123 5 rfl (S 4 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 25 381 2 5 (by decide) (by decide) (S 5 1 rfl (S 0 0 rfl (Z 1))) (S 160 142 rfl (S 141 19 rfl (S 18 9 rfl (S 8 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 25 388 3 7 (by decide) (by decide) (S 12 12 rfl (S 11 1 rfl (S 0 0 rfl (Z 1)))) (S 543 81 rfl (S 80 58 rfl (S 57 23 rfl (S 22 12 rfl (S 11 11 rfl (S 10 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 25 396 3 7 (by decide) (by decide) (S 20 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1)))) (S 565 59 rfl (S 58 35 rfl (S 34 24 rfl (S 23 11 rfl (S 10 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 25 419 3 7 (by decide) (by decide) (S 18 6 rfl (S 5 1 rfl (S 0 0 rfl (Z 1)))) (S 560 64 rfl (S 63 49 rfl (S 48 15 rfl (S 14 4 rfl (S 3 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 25 433 2 5 (by decide) (by decide) (S 7 1 rfl (S 0 0 rfl (Z 1))) (S 613 11 rfl (S 10 9 rfl (S 8 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 25 444 3 7 (by decide) (by decide) (S 18 6 rfl (S 5 1 rfl (S 0 0 rfl (Z 1)))) (S 260 103 rfl (S 102 55 rfl (S 54 48 rfl (S 47 7 rfl (S 6 6 rfl (S 5 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 25 452 2 5 (by decide) (by decide) (S 1 1 rfl (S 0 0 rfl (Z 1))) (S 553 71 rfl (S 70 57 rfl (S 56 14 rfl (S 13 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 25 477 2 5 (by decide) (by decide) (S 1 1 rfl (S 0 0 rfl (Z 1))) (S 28 16 rfl (S 15 13 rfl (S 12 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 25 482 4 9 (by decide) (by decide) (S 6 4 rfl (S 3 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1))))) (S 448 176 rfl (S 175 97 rfl (S 96 79 rfl (S 78 18 rfl (S 17 7 rfl (S 6 4 rfl (S 3 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))))))))) rfl n hn h
  · exact ck 25 487 2 5 (by decide) (by decide) (S 11 1 rfl (S 0 0 rfl (Z 1))) (S 293 37 rfl (S 36 35 rfl (S 34 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 25 496 3 7 (by decide) (by decide) (S 20 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1)))) (S 390 234 rfl (S 233 157 rfl (S 156 77 rfl (S 76 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 25 512 2 5 (by decide) (by decide) (S 11 1 rfl (S 0 0 rfl (Z 1))) (S 268 87 rfl (S 86 8 rfl (S 7 7 rfl (S 6 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 25 547 3 7 (by decide) (by decide) (S 21 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))) (S 458 166 rfl (S 165 127 rfl (S 126 39 rfl (S 38 10 rfl (S 9 9 rfl (S 8 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 25 552 2 5 (by decide) (by decide) (S 1 1 rfl (S 0 0 rfl (Z 1))) (S 328 296 rfl (S 295 33 rfl (S 32 32 rfl (S 31 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 25 558 2 5 (by decide) (by decide) (S 7 1 rfl (S 0 0 rfl (Z 1))) (S 113 55 rfl (S 54 4 rfl (S 3 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 25 587 2 5 (by decide) (by decide) (S 11 1 rfl (S 0 0 rfl (Z 1))) (S 193 43 rfl (S 42 22 rfl (S 21 21 rfl (S 20 1 rfl (S 0 0 rfl (Z 1)))))) rfl n hn h
  · exact ck 25 594 3 7 (by decide) (by decide) (S 18 6 rfl (S 5 1 rfl (S 0 0 rfl (Z 1)))) (S 335 289 rfl (S 288 47 rfl (S 46 7 rfl (S 6 5 rfl (S 4 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 25 596 3 7 (by decide) (by decide) (S 20 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1)))) (S 215 193 rfl (S 192 23 rfl (S 22 9 rfl (S 8 5 rfl (S 4 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h

lemma solve_const_27 (n : ℕ) (hn : 27 ≤ n) (hmem : n % 729 ∈ [34, 41, 61, 64, 97, 122, 142, 160, 194, 250, 268, 275, 305, 313, 352, 358, 386, 446, 484, 509, 574, 592, 680, 712]) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧ Nat.gcd n m = 1 ∧ cfLen (n ^ 2) (m ^ 2) = 2 * cfLen n m := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact ck 27 34 3 7 (by decide) (by decide) (S 6 6 rfl (S 5 1 rfl (S 0 0 rfl (Z 1)))) (S 426 302 rfl (S 301 125 rfl (S 124 52 rfl (S 51 21 rfl (S 20 10 rfl (S 9 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 27 41 3 7 (by decide) (by decide) (S 13 13 rfl (S 12 1 rfl (S 0 0 rfl (Z 1)))) (S 222 60 rfl (S 59 43 rfl (S 42 17 rfl (S 16 9 rfl (S 8 8 rfl (S 7 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 27 61 3 7 (by decide) (by decide) (S 6 6 rfl (S 5 1 rfl (S 0 0 rfl (Z 1)))) (S 75 45 rfl (S 44 31 rfl (S 30 14 rfl (S 13 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 27 64 4 9 (by decide) (by decide) (S 9 7 rfl (S 6 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1))))) (S 450 278 rfl (S 277 173 rfl (S 172 105 rfl (S 104 68 rfl (S 67 37 rfl (S 36 31 rfl (S 30 6 rfl (S 5 1 rfl (S 0 0 rfl (Z 1)))))))))) rfl n hn h
  · exact ck 27 97 4 9 (by decide) (by decide) (S 15 11 rfl (S 10 5 rfl (S 4 1 rfl (S 0 0 rfl (Z 1))))) (S 660 68 rfl (S 67 49 rfl (S 48 19 rfl (S 18 11 rfl (S 10 8 rfl (S 7 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))))) rfl n hn h
  · exact ck 27 122 3 7 (by decide) (by decide) (S 13 13 rfl (S 12 1 rfl (S 0 0 rfl (Z 1)))) (S 303 121 rfl (S 120 62 rfl (S 61 59 rfl (S 58 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 27 142 3 7 (by decide) (by decide) (S 6 6 rfl (S 5 1 rfl (S 0 0 rfl (Z 1)))) (S 480 248 rfl (S 247 233 rfl (S 232 15 rfl (S 14 8 rfl (S 7 7 rfl (S 6 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 27 160 3 7 (by decide) (by decide) (S 24 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))) (S 84 49 rfl (S 48 36 rfl (S 35 13 rfl (S 12 10 rfl (S 9 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 27 194 3 7 (by decide) (by decide) (S 4 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))) (S 456 272 rfl (S 271 185 rfl (S 184 87 rfl (S 86 11 rfl (S 10 10 rfl (S 9 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 27 250 3 7 (by decide) (by decide) (S 6 6 rfl (S 5 1 rfl (S 0 0 rfl (Z 1)))) (S 534 194 rfl (S 193 147 rfl (S 146 47 rfl (S 46 6 rfl (S 5 5 rfl (S 4 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 27 268 3 7 (by decide) (by decide) (S 24 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))) (S 381 347 rfl (S 346 35 rfl (S 34 32 rfl (S 31 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 27 275 3 7 (by decide) (by decide) (S 4 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))) (S 537 191 rfl (S 190 156 rfl (S 155 35 rfl (S 34 16 rfl (S 15 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 27 305 4 9 (by decide) (by decide) (S 7 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1))))) (S 441 287 rfl (S 286 155 rfl (S 154 132 rfl (S 131 23 rfl (S 22 17 rfl (S 16 6 rfl (S 5 5 rfl (S 4 1 rfl (S 0 0 rfl (Z 1)))))))))) rfl n hn h
  · exact ck 27 313 4 9 (by decide) (by decide) (S 15 11 rfl (S 10 5 rfl (S 4 1 rfl (S 0 0 rfl (Z 1))))) (S 282 163 rfl (S 162 120 rfl (S 119 43 rfl (S 42 34 rfl (S 33 9 rfl (S 8 7 rfl (S 6 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))))) rfl n hn h
  · exact ck 27 352 1 3 (by decide) (by decide) (S 0 0 rfl (Z 1)) (S 702 26 rfl (S 25 1 rfl (S 0 0 rfl (Z 1)))) rfl n hn h
  · exact ck 27 358 3 7 (by decide) (by decide) (S 6 6 rfl (S 5 1 rfl (S 0 0 rfl (Z 1)))) (S 588 140 rfl (S 139 29 rfl (S 28 24 rfl (S 23 5 rfl (S 4 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 27 386 4 9 (by decide) (by decide) (S 7 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1))))) (S 279 169 rfl (S 168 111 rfl (S 110 58 rfl (S 57 53 rfl (S 52 5 rfl (S 4 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))))) rfl n hn h
  · exact ck 27 446 3 7 (by decide) (by decide) (S 13 13 rfl (S 12 1 rfl (S 0 0 rfl (Z 1)))) (S 627 101 rfl (S 100 22 rfl (S 21 13 rfl (S 12 9 rfl (S 8 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 27 484 3 7 (by decide) (by decide) (S 24 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))) (S 246 235 rfl (S 234 12 rfl (S 11 7 rfl (S 6 5 rfl (S 4 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 27 509 4 9 (by decide) (by decide) (S 22 4 rfl (S 3 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1))))) (S 285 157 rfl (S 156 129 rfl (S 128 28 rfl (S 27 17 rfl (S 16 11 rfl (S 10 6 rfl (S 5 5 rfl (S 4 1 rfl (S 0 0 rfl (Z 1)))))))))) rfl n hn h
  · exact ck 27 574 3 7 (by decide) (by decide) (S 6 6 rfl (S 5 1 rfl (S 0 0 rfl (Z 1)))) (S 696 32 rfl (S 31 25 rfl (S 24 7 rfl (S 6 4 rfl (S 3 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 27 592 3 7 (by decide) (by decide) (S 24 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))) (S 543 185 rfl (S 184 174 rfl (S 173 11 rfl (S 10 9 rfl (S 8 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 27 680 3 7 (by decide) (by decide) (S 4 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))) (S 213 87 rfl (S 86 40 rfl (S 39 7 rfl (S 6 5 rfl (S 4 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))) rfl n hn h
  · exact ck 27 712 4 9 (by decide) (by decide) (S 9 7 rfl (S 6 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1))))) (S 288 151 rfl (S 150 138 rfl (S 137 13 rfl (S 12 8 rfl (S 7 5 rfl (S 4 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))))) rfl n hn h

lemma aff3_mod9_2 (t : ℕ) :
    1 ≤ (12 * t + 25) ∧ (12 * t + 25) ≤ (36 * t + 74) ∧ Nat.gcd (36 * t + 74) (12 * t + 25) = 1 ∧
    cfLen ((36 * t + 74) ^ 2) ((12 * t + 25) ^ 2) = 2 * cfLen (36 * t + 74) (12 * t + 25) := by
  have s0 := terminal (12 * t + 24) (by omega)
  have s1 := prepend_eq (1) (Nat.succ_pos 0) s0 (c := 12 * t + 25) (by ring)
  have s2 := prepend_eq (2) (Nat.succ_pos 1) s1 (c := 36 * t + 74) (by ring)
  have q0 := terminal (2 * t + 4) (by omega)
  have q1 := prepend_eq (7) (Nat.succ_pos 6) q0 (c := 14 * t + 29) (by ring)
  have q2 := prepend_eq (5) (Nat.succ_pos 4) q1 (c := 72 * t + 149) (by ring)
  have q3 := prepend_eq (2 * t + 3) (Nat.add_pos_right _ (Nat.succ_pos 2)) q2 (c := 144 * t ^ 2 + 528 * t + 476) (by ring)
  have q4 := prepend_eq (1) (Nat.succ_pos 0) q3 (c := (12 * t + 25) ^ 2) (by ring)
  have q5 := prepend_eq (8) (Nat.succ_pos 7) q4 (c := (36 * t + 74) ^ 2) (by ring)
  exact ⟨by omega, by omega, s2.2.2.1, by rw [s2.2.2.2, q5.2.2.2]⟩

lemma aff3_mod9_2_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 36 = 2) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  obtain ⟨t, rfl⟩ : ∃ t, n = 36 * t + 74 := ⟨(n - 74) / 36, by omega⟩
  exact ⟨12 * t + 25, aff3_mod9_2 t⟩

lemma aff3_mod27_3 (t : ℕ) :
    1 ≤ (72 * t + 163) ∧ (72 * t + 163) ≤ (108 * t + 246) ∧ Nat.gcd (108 * t + 246) (72 * t + 163) = 1 ∧
    cfLen ((108 * t + 246) ^ 2) ((72 * t + 163) ^ 2) = 2 * cfLen (108 * t + 246) (72 * t + 163) := by
  have s0 := terminal (2) (by decide)
  have s1 := prepend_eq (1) (Nat.succ_pos 0) s0 (c := 3) (rfl)
  have s2 := prepend_eq (12 * t + 26) (Nat.add_pos_right _ (Nat.succ_pos 25)) s1 (c := 36 * t + 80) (by ring)
  have s3 := prepend_eq (1) (Nat.succ_pos 0) s2 (c := 36 * t + 83) (by ring)
  have s4 := prepend_eq (1) (Nat.succ_pos 0) s3 (c := 72 * t + 163) (by ring)
  have s5 := prepend_eq (1) (Nat.succ_pos 0) s4 (c := 108 * t + 246) (by ring)
  have q0 := terminal (2) (by decide)
  have q1 := prepend_eq (3) (Nat.succ_pos 2) q0 (c := 7) (rfl)
  have q2 := prepend_eq (1) (Nat.succ_pos 0) q1 (c := 9) (rfl)
  have q3 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q2 (c := 9 * t + 16) (by ring)
  have q4 := prepend_eq (2) (Nat.succ_pos 1) q3 (c := 18 * t + 41) (by ring)
  have q5 := prepend_eq (35) (Nat.succ_pos 34) q4 (c := 639 * t + 1451) (by ring)
  have q6 := prepend_eq (1) (Nat.succ_pos 0) q5 (c := 657 * t + 1492) (by ring)
  have q7 := prepend_eq (1) (Nat.succ_pos 0) q6 (c := 1296 * t + 2943) (by ring)
  have q8 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q7 (c := 1296 * t ^ 2 + 4896 * t + 4435) (by ring)
  have q9 := prepend_eq (1) (Nat.succ_pos 0) q8 (c := 1296 * t ^ 2 + 6192 * t + 7378) (by ring)
  have q10 := prepend_eq (3) (Nat.succ_pos 2) q9 (c := (72 * t + 163) ^ 2) (by ring)
  have q11 := prepend_eq (2) (Nat.succ_pos 1) q10 (c := (108 * t + 246) ^ 2) (by ring)
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

lemma aff3_mod27_3_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 108 = 30) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h138 : n = 138
  · subst h138; exact ⟨29, by decide, by decide, by decide, by have hs : cfLen 138 29 = 4 := S 28 22 rfl (S 21 7 rfl (S 6 1 rfl (S 0 0 rfl (Z 1)))); have hq : cfLen 19044 841 = 8 := S 840 542 rfl (S 541 299 rfl (S 298 243 rfl (S 242 56 rfl (S 55 19 rfl (S 18 18 rfl (S 17 1 rfl (S 0 0 rfl (Z 1)))))))); change cfLen 19044 841 = 2 * cfLen 138 29; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 108 * t + 246 := ⟨(n - 246) / 108, by omega⟩
  exact ⟨72 * t + 163, aff3_mod27_3 t⟩

lemma aff3_mod27_18 (t : ℕ) :
    1 ≤ (72 * t + 155) ∧ (72 * t + 155) ≤ (108 * t + 234) ∧ Nat.gcd (108 * t + 234) (72 * t + 155) = 1 ∧
    cfLen ((108 * t + 234) ^ 2) ((72 * t + 155) ^ 2) = 2 * cfLen (108 * t + 234) (72 * t + 155) := by
  have s0 := terminal (3) (by decide)
  have s1 := prepend_eq (12 * t + 25) (Nat.add_pos_right _ (Nat.succ_pos 24)) s0 (c := 36 * t + 76) (by ring)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 36 * t + 79) (by ring)
  have s3 := prepend_eq (1) (Nat.succ_pos 0) s2 (c := 72 * t + 155) (by ring)
  have s4 := prepend_eq (1) (Nat.succ_pos 0) s3 (c := 108 * t + 234) (by ring)
  have q0 := terminal (3) (by decide)
  have q1 := prepend_eq (9 * t + 19) (Nat.add_pos_right _ (Nat.succ_pos 18)) q0 (c := 27 * t + 58) (by ring)
  have q2 := prepend_eq (9) (Nat.succ_pos 8) q1 (c := 243 * t + 525) (by ring)
  have q3 := prepend_eq (1) (Nat.succ_pos 0) q2 (c := 270 * t + 583) (by ring)
  have q4 := prepend_eq (1) (Nat.succ_pos 0) q3 (c := 513 * t + 1108) (by ring)
  have q5 := prepend_eq (2) (Nat.succ_pos 1) q4 (c := 1296 * t + 2799) (by ring)
  have q6 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q5 (c := 1296 * t ^ 2 + 4608 * t + 3907) (by ring)
  have q7 := prepend_eq (1) (Nat.succ_pos 0) q6 (c := 1296 * t ^ 2 + 5904 * t + 6706) (by ring)
  have q8 := prepend_eq (3) (Nat.succ_pos 2) q7 (c := (72 * t + 155) ^ 2) (by ring)
  have q9 := prepend_eq (2) (Nat.succ_pos 1) q8 (c := (108 * t + 234) ^ 2) (by ring)
  exact ⟨by omega, by omega, s4.2.2.1, by rw [s4.2.2.2, q9.2.2.2]⟩

lemma aff3_mod27_18_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 108 = 18) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h126 : n = 126
  · subst h126; exact ⟨47, by decide, by decide, by decide, by have hs : cfLen 126 47 = 5 := S 46 32 rfl (S 31 15 rfl (S 14 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1))))); have hq : cfLen 15876 2209 = 10 := S 2208 413 rfl (S 412 144 rfl (S 143 125 rfl (S 124 19 rfl (S 18 11 rfl (S 10 8 rfl (S 7 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))))); change cfLen 15876 2209 = 2 * cfLen 126 47; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 108 * t + 234 := ⟨(n - 234) / 108, by omega⟩
  exact ⟨72 * t + 155, aff3_mod27_18 t⟩

lemma aff3_mod27_21 (t : ℕ) :
    1 ≤ (72 * t + 139) ∧ (72 * t + 139) ≤ (108 * t + 210) ∧ Nat.gcd (108 * t + 210) (72 * t + 139) = 1 ∧
    cfLen ((108 * t + 210) ^ 2) ((72 * t + 139) ^ 2) = 2 * cfLen (108 * t + 210) (72 * t + 139) := by
  have s0 := terminal (2) (by decide)
  have s1 := prepend_eq (1) (Nat.succ_pos 0) s0 (c := 3) (rfl)
  have s2 := prepend_eq (12 * t + 22) (Nat.add_pos_right _ (Nat.succ_pos 21)) s1 (c := 36 * t + 68) (by ring)
  have s3 := prepend_eq (1) (Nat.succ_pos 0) s2 (c := 36 * t + 71) (by ring)
  have s4 := prepend_eq (1) (Nat.succ_pos 0) s3 (c := 72 * t + 139) (by ring)
  have s5 := prepend_eq (1) (Nat.succ_pos 0) s4 (c := 108 * t + 210) (by ring)
  have q0 := terminal (2) (by decide)
  have q1 := prepend_eq (3) (Nat.succ_pos 2) q0 (c := 7) (rfl)
  have q2 := prepend_eq (1) (Nat.succ_pos 0) q1 (c := 9) (rfl)
  have q3 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q2 (c := 9 * t + 16) (by ring)
  have q4 := prepend_eq (6) (Nat.succ_pos 5) q3 (c := 54 * t + 105) (by ring)
  have q5 := prepend_eq (3) (Nat.succ_pos 2) q4 (c := 171 * t + 331) (by ring)
  have q6 := prepend_eq (1) (Nat.succ_pos 0) q5 (c := 225 * t + 436) (by ring)
  have q7 := prepend_eq (5) (Nat.succ_pos 4) q6 (c := 1296 * t + 2511) (by ring)
  have q8 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q7 (c := 1296 * t ^ 2 + 4032 * t + 2947) (by ring)
  have q9 := prepend_eq (1) (Nat.succ_pos 0) q8 (c := 1296 * t ^ 2 + 5328 * t + 5458) (by ring)
  have q10 := prepend_eq (3) (Nat.succ_pos 2) q9 (c := (72 * t + 139) ^ 2) (by ring)
  have q11 := prepend_eq (2) (Nat.succ_pos 1) q10 (c := (108 * t + 210) ^ 2) (by ring)
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

lemma aff3_mod27_21_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 108 = 102) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h102 : n = 102
  · subst h102; exact ⟨29, by decide, by decide, by decide, by have hs : cfLen 102 29 = 4 := S 28 15 rfl (S 14 14 rfl (S 13 1 rfl (S 0 0 rfl (Z 1)))); have hq : cfLen 10404 841 = 8 := S 840 312 rfl (S 311 217 rfl (S 216 95 rfl (S 94 27 rfl (S 26 14 rfl (S 13 13 rfl (S 12 1 rfl (S 0 0 rfl (Z 1)))))))); change cfLen 10404 841 = 2 * cfLen 102 29; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 108 * t + 210 := ⟨(n - 210) / 108, by omega⟩
  exact ⟨72 * t + 139, aff3_mod27_21 t⟩

lemma aff3_mod27_6 (t : ℕ) :
    1 ≤ (36 * t + 37) ∧ (36 * t + 37) ≤ (108 * t + 114) ∧ Nat.gcd (108 * t + 114) (36 * t + 37) = 1 ∧
    cfLen ((108 * t + 114) ^ 2) ((36 * t + 37) ^ 2) = 2 * cfLen (108 * t + 114) (36 * t + 37) := by
  have s0 := terminal (3) (by decide)
  have s1 := prepend_eq (12 * t + 12) (Nat.add_pos_right _ (Nat.succ_pos 11)) s0 (c := 36 * t + 37) (by ring)
  have s2 := prepend_eq (3) (Nat.succ_pos 2) s1 (c := 108 * t + 114) (by ring)
  have q0 := terminal (9) (by decide)
  have q1 := prepend_eq (2 * t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q0 (c := 18 * t + 10) (by ring)
  have q2 := prepend_eq (1) (Nat.succ_pos 0) q1 (c := 18 * t + 19) (by ring)
  have q3 := prepend_eq (35) (Nat.succ_pos 34) q2 (c := 648 * t + 675) (by ring)
  have q4 := prepend_eq (2 * t + 2) (Nat.add_pos_right _ (Nat.succ_pos 1)) q3 (c := (36 * t + 37) ^ 2) (by ring)
  have q5 := prepend_eq (9) (Nat.succ_pos 8) q4 (c := (108 * t + 114) ^ 2) (by ring)
  exact ⟨by omega, by omega, s2.2.2.1, by rw [s2.2.2.2, q5.2.2.2]⟩

lemma aff3_mod27_6_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 108 = 6) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  obtain ⟨t, rfl⟩ : ∃ t, n = 108 * t + 114 := ⟨(n - 114) / 108, by omega⟩
  exact ⟨36 * t + 37, aff3_mod27_6 t⟩

lemma aff3_mod27_9 (t : ℕ) :
    1 ≤ (36 * t + 29) ∧ (36 * t + 29) ≤ (108 * t + 90) ∧ Nat.gcd (108 * t + 90) (36 * t + 29) = 1 ∧
    cfLen ((108 * t + 90) ^ 2) ((36 * t + 29) ^ 2) = 2 * cfLen (108 * t + 90) (36 * t + 29) := by
  have s0 := terminal (2) (by decide)
  have s1 := prepend_eq (1) (Nat.succ_pos 0) s0 (c := 3) (rfl)
  have s2 := prepend_eq (12 * t + 9) (Nat.add_pos_right _ (Nat.succ_pos 8)) s1 (c := 36 * t + 29) (by ring)
  have s3 := prepend_eq (3) (Nat.succ_pos 2) s2 (c := 108 * t + 90) (by ring)
  have q0 := terminal (3) (by decide)
  have q1 := prepend_eq (18 * t + 14) (Nat.add_pos_right _ (Nat.succ_pos 13)) q0 (c := 54 * t + 43) (by ring)
  have q2 := prepend_eq (2) (Nat.succ_pos 1) q1 (c := 108 * t + 89) (by ring)
  have q3 := prepend_eq (2) (Nat.succ_pos 1) q2 (c := 270 * t + 221) (by ring)
  have q4 := prepend_eq (1) (Nat.succ_pos 0) q3 (c := 378 * t + 310) (by ring)
  have q5 := prepend_eq (1) (Nat.succ_pos 0) q4 (c := 648 * t + 531) (by ring)
  have q6 := prepend_eq (2 * t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q5 (c := (36 * t + 29) ^ 2) (by ring)
  have q7 := prepend_eq (9) (Nat.succ_pos 8) q6 (c := (108 * t + 90) ^ 2) (by ring)
  exact ⟨by omega, by omega, s3.2.2.1, by rw [s3.2.2.2, q7.2.2.2]⟩

lemma aff3_mod27_9_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 108 = 90) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  obtain ⟨t, rfl⟩ : ∃ t, n = 108 * t + 90 := ⟨(n - 90) / 108, by omega⟩
  exact ⟨36 * t + 29, aff3_mod27_9 t⟩

lemma aff3_mod27_12 (t : ℕ) :
    1 ≤ (36 * t + 59) ∧ (36 * t + 59) ≤ (108 * t + 174) ∧ Nat.gcd (108 * t + 174) (36 * t + 59) = 1 ∧
    cfLen ((108 * t + 174) ^ 2) ((36 * t + 59) ^ 2) = 2 * cfLen (108 * t + 174) (36 * t + 59) := by
  have s0 := terminal (2) (by decide)
  have s1 := prepend_eq (1) (Nat.succ_pos 0) s0 (c := 3) (rfl)
  have s2 := prepend_eq (12 * t + 18) (Nat.add_pos_right _ (Nat.succ_pos 17)) s1 (c := 36 * t + 56) (by ring)
  have s3 := prepend_eq (1) (Nat.succ_pos 0) s2 (c := 36 * t + 59) (by ring)
  have s4 := prepend_eq (2) (Nat.succ_pos 1) s3 (c := 108 * t + 174) (by ring)
  have q0 := terminal (8) (by decide)
  have q1 := prepend_eq (1) (Nat.succ_pos 0) q0 (c := 9) (rfl)
  have q2 := prepend_eq (2 * t + 2) (Nat.add_pos_right _ (Nat.succ_pos 1)) q1 (c := 18 * t + 26) (by ring)
  have q3 := prepend_eq (2) (Nat.succ_pos 1) q2 (c := 36 * t + 61) (by ring)
  have q4 := prepend_eq (1) (Nat.succ_pos 0) q3 (c := 54 * t + 87) (by ring)
  have q5 := prepend_eq (3) (Nat.succ_pos 2) q4 (c := 198 * t + 322) (by ring)
  have q6 := prepend_eq (3) (Nat.succ_pos 2) q5 (c := 648 * t + 1053) (by ring)
  have q7 := prepend_eq (2 * t + 2) (Nat.add_pos_right _ (Nat.succ_pos 1)) q6 (c := 1296 * t ^ 2 + 3600 * t + 2428) (by ring)
  have q8 := prepend_eq (1) (Nat.succ_pos 0) q7 (c := (36 * t + 59) ^ 2) (by ring)
  have q9 := prepend_eq (8) (Nat.succ_pos 7) q8 (c := (108 * t + 174) ^ 2) (by ring)
  exact ⟨by omega, by omega, s4.2.2.1, by rw [s4.2.2.2, q9.2.2.2]⟩

lemma aff3_mod27_12_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 108 = 66) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  obtain ⟨t, rfl⟩ : ∃ t, n = 108 * t + 174 := ⟨(n - 174) / 108, by omega⟩
  exact ⟨36 * t + 59, aff3_mod27_12 t⟩

lemma aff3_mod27_26 (t : ℕ) :
    1 ≤ (108 * t + 131) ∧ (108 * t + 131) ≤ (108 * t + 134) ∧ Nat.gcd (108 * t + 134) (108 * t + 131) = 1 ∧
    cfLen ((108 * t + 134) ^ 2) ((108 * t + 131) ^ 2) = 2 * cfLen (108 * t + 134) (108 * t + 131) := by
  have s0 := terminal (2) (by decide)
  have s1 := prepend_eq (1) (Nat.succ_pos 0) s0 (c := 3) (rfl)
  have s2 := prepend_eq (36 * t + 43) (Nat.add_pos_right _ (Nat.succ_pos 42)) s1 (c := 108 * t + 131) (by ring)
  have s3 := prepend_eq (1) (Nat.succ_pos 0) s2 (c := 108 * t + 134) (by ring)
  have q0 := terminal (27) (by decide)
  have q1 := prepend_eq (2 * t + 2) (Nat.add_pos_right _ (Nat.succ_pos 1)) q0 (c := 54 * t + 55) (by ring)
  have q2 := prepend_eq (2) (Nat.succ_pos 1) q1 (c := 108 * t + 137) (by ring)
  have q3 := prepend_eq (2) (Nat.succ_pos 1) q2 (c := 270 * t + 329) (by ring)
  have q4 := prepend_eq (1) (Nat.succ_pos 0) q3 (c := 378 * t + 466) (by ring)
  have q5 := prepend_eq (1) (Nat.succ_pos 0) q4 (c := 648 * t + 795) (by ring)
  have q6 := prepend_eq (18 * t + 21) (Nat.add_pos_right _ (Nat.succ_pos 20)) q5 (c := (108 * t + 131) ^ 2) (by ring)
  have q7 := prepend_eq (1) (Nat.succ_pos 0) q6 (c := (108 * t + 134) ^ 2) (by ring)
  exact ⟨by omega, by omega, s3.2.2.1, by rw [s3.2.2.2, q7.2.2.2]⟩

lemma aff3_mod27_26_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 108 = 26) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  obtain ⟨t, rfl⟩ : ∃ t, n = 108 * t + 134 := ⟨(n - 134) / 108, by omega⟩
  exact ⟨108 * t + 131, aff3_mod27_26 t⟩

lemma aff5_mod125_3 (t : ℕ) :
    1 ≤ (500 * t + 873) ∧ (500 * t + 873) ≤ (500 * t + 878) ∧ Nat.gcd (500 * t + 878) (500 * t + 873) = 1 ∧
    cfLen ((500 * t + 878) ^ 2) ((500 * t + 873) ^ 2) = 2 * cfLen (500 * t + 878) (500 * t + 873) := by
  have s0 := terminal (2) (by decide)
  have s1 := prepend_eq (1) (Nat.succ_pos 0) s0 (c := 3) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 5) (rfl)
  have s3 := prepend_eq (100 * t + 174) (Nat.add_pos_right _ (Nat.succ_pos 173)) s2 (c := 500 * t + 873) (by ring)
  have s4 := prepend_eq (1) (Nat.succ_pos 0) s3 (c := 500 * t + 878) (by ring)
  have q0 := terminal (4) (by decide)
  have q1 := prepend_eq (3) (Nat.succ_pos 2) q0 (c := 13) (rfl)
  have q2 := prepend_eq (4) (Nat.succ_pos 3) q1 (c := 56) (rfl)
  have q3 := prepend_eq (1) (Nat.succ_pos 0) q2 (c := 69) (rfl)
  have q4 := prepend_eq (1) (Nat.succ_pos 0) q3 (c := 125) (rfl)
  have q5 := prepend_eq (2 * t + 2) (Nat.add_pos_right _ (Nat.succ_pos 1)) q4 (c := 250 * t + 319) (by ring)
  have q6 := prepend_eq (1) (Nat.succ_pos 0) q5 (c := 250 * t + 444) (by ring)
  have q7 := prepend_eq (19) (Nat.succ_pos 18) q6 (c := 5000 * t + 8755) (by ring)
  have q8 := prepend_eq (50 * t + 87) (Nat.add_pos_right _ (Nat.succ_pos 86)) q7 (c := (500 * t + 873) ^ 2) (by ring)
  have q9 := prepend_eq (1) (Nat.succ_pos 0) q8 (c := (500 * t + 878) ^ 2) (by ring)
  exact ⟨by omega, by omega, s4.2.2.1, by rw [s4.2.2.2, q9.2.2.2]⟩

lemma aff5_mod125_3_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 500 = 378) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h378 : n = 378
  · subst h378; exact ⟨43, by decide, by decide, by decide, by have hs : cfLen 378 43 = 6 := S 42 34 rfl (S 33 9 rfl (S 8 7 rfl (S 6 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))); have hq : cfLen 142884 1849 = 12 := S 1848 511 rfl (S 510 316 rfl (S 315 195 rfl (S 194 121 rfl (S 120 74 rfl (S 73 47 rfl (S 46 27 rfl (S 26 20 rfl (S 19 7 rfl (S 6 6 rfl (S 5 1 rfl (S 0 0 rfl (Z 1)))))))))))); change cfLen 142884 1849 = 2 * cfLen 378 43; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 500 * t + 878 := ⟨(n - 878) / 500, by omega⟩
  exact ⟨500 * t + 873, aff5_mod125_3 t⟩

lemma aff5_mod125_5 (t : ℕ) :
    1 ≤ (100 * t + 127) ∧ (100 * t + 127) ≤ (500 * t + 630) ∧ Nat.gcd (500 * t + 630) (100 * t + 127) = 1 ∧
    cfLen ((500 * t + 630) ^ 2) ((100 * t + 127) ^ 2) = 2 * cfLen (500 * t + 630) (100 * t + 127) := by
  have s0 := terminal (2) (by decide)
  have s1 := prepend_eq (2) (Nat.succ_pos 1) s0 (c := 5) (rfl)
  have s2 := prepend_eq (20 * t + 24) (Nat.add_pos_right _ (Nat.succ_pos 23)) s1 (c := 100 * t + 122) (by ring)
  have s3 := prepend_eq (1) (Nat.succ_pos 0) s2 (c := 100 * t + 127) (by ring)
  have s4 := prepend_eq (4) (Nat.succ_pos 3) s3 (c := 500 * t + 630) (by ring)
  have q0 := terminal (4) (by decide)
  have q1 := prepend_eq (1) (Nat.succ_pos 0) q0 (c := 5) (rfl)
  have q2 := prepend_eq (50 * t + 62) (Nat.add_pos_right _ (Nat.succ_pos 61)) q1 (c := 250 * t + 314) (by ring)
  have q3 := prepend_eq (2) (Nat.succ_pos 1) q2 (c := 500 * t + 633) (by ring)
  have q4 := prepend_eq (4) (Nat.succ_pos 3) q3 (c := 2250 * t + 2846) (by ring)
  have q5 := prepend_eq (1) (Nat.succ_pos 0) q4 (c := 2750 * t + 3479) (by ring)
  have q6 := prepend_eq (1) (Nat.succ_pos 0) q5 (c := 5000 * t + 6325) (by ring)
  have q7 := prepend_eq (2 * t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q6 (c := 10000 * t ^ 2 + 20400 * t + 9804) (by ring)
  have q8 := prepend_eq (1) (Nat.succ_pos 0) q7 (c := (100 * t + 127) ^ 2) (by ring)
  have q9 := prepend_eq (24) (Nat.succ_pos 23) q8 (c := (500 * t + 630) ^ 2) (by ring)
  exact ⟨by omega, by omega, s4.2.2.1, by rw [s4.2.2.2, q9.2.2.2]⟩

lemma aff5_mod125_5_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 500 = 130) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h130 : n = 130
  · subst h130; exact ⟨3, by decide, by decide, by decide, by have hs : cfLen 130 3 = 2 := S 2 1 rfl (S 0 0 rfl (Z 1)); have hq : cfLen 16900 9 = 4 := S 8 7 rfl (S 6 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))); change cfLen 16900 9 = 2 * cfLen 130 3; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 500 * t + 630 := ⟨(n - 630) / 500, by omega⟩
  exact ⟨100 * t + 127, aff5_mod125_5 t⟩

lemma aff5_mod125_10 (t : ℕ) :
    1 ≤ (100 * t + 101) ∧ (100 * t + 101) ≤ (500 * t + 510) ∧ Nat.gcd (500 * t + 510) (100 * t + 101) = 1 ∧
    cfLen ((500 * t + 510) ^ 2) ((100 * t + 101) ^ 2) = 2 * cfLen (500 * t + 510) (100 * t + 101) := by
  have s0 := terminal (5) (by decide)
  have s1 := prepend_eq (20 * t + 20) (Nat.add_pos_right _ (Nat.succ_pos 19)) s0 (c := 100 * t + 101) (by ring)
  have s2 := prepend_eq (5) (Nat.succ_pos 4) s1 (c := 500 * t + 510) (by ring)
  have q0 := terminal (25) (by decide)
  have q1 := prepend_eq (2 * t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q0 (c := 50 * t + 26) (by ring)
  have q2 := prepend_eq (1) (Nat.succ_pos 0) q1 (c := 50 * t + 51) (by ring)
  have q3 := prepend_eq (99) (Nat.succ_pos 98) q2 (c := 5000 * t + 5075) (by ring)
  have q4 := prepend_eq (2 * t + 2) (Nat.add_pos_right _ (Nat.succ_pos 1)) q3 (c := (100 * t + 101) ^ 2) (by ring)
  have q5 := prepend_eq (25) (Nat.succ_pos 24) q4 (c := (500 * t + 510) ^ 2) (by ring)
  exact ⟨by omega, by omega, s2.2.2.1, by rw [s2.2.2.2, q5.2.2.2]⟩

lemma aff5_mod125_10_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 500 = 10) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  obtain ⟨t, rfl⟩ : ∃ t, n = 500 * t + 510 := ⟨(n - 510) / 500, by omega⟩
  exact ⟨100 * t + 101, aff5_mod125_10 t⟩

lemma aff5_mod125_30 (t : ℕ) :
    1 ≤ (200 * t + 411) ∧ (200 * t + 411) ≤ (500 * t + 1030) ∧ Nat.gcd (500 * t + 1030) (200 * t + 411) = 1 ∧
    cfLen ((500 * t + 1030) ^ 2) ((200 * t + 411) ^ 2) = 2 * cfLen (500 * t + 1030) (200 * t + 411) := by
  have s0 := terminal (2) (by decide)
  have s1 := prepend_eq (1) (Nat.succ_pos 0) s0 (c := 3) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 5) (rfl)
  have s3 := prepend_eq (20 * t + 40) (Nat.add_pos_right _ (Nat.succ_pos 39)) s2 (c := 100 * t + 203) (by ring)
  have s4 := prepend_eq (1) (Nat.succ_pos 0) s3 (c := 100 * t + 208) (by ring)
  have s5 := prepend_eq (1) (Nat.succ_pos 0) s4 (c := 200 * t + 411) (by ring)
  have s6 := prepend_eq (2) (Nat.succ_pos 1) s5 (c := 500 * t + 1030) (by ring)
  have q0 := terminal (6) (by decide)
  have q1 := prepend_eq (3) (Nat.succ_pos 2) q0 (c := 19) (rfl)
  have q2 := prepend_eq (1) (Nat.succ_pos 0) q1 (c := 25) (rfl)
  have q3 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q2 (c := 25 * t + 44) (by ring)
  have q4 := prepend_eq (3) (Nat.succ_pos 2) q3 (c := 75 * t + 157) (by ring)
  have q5 := prepend_eq (2) (Nat.succ_pos 1) q4 (c := 175 * t + 358) (by ring)
  have q6 := prepend_eq (1) (Nat.succ_pos 0) q5 (c := 250 * t + 515) (by ring)
  have q7 := prepend_eq (3) (Nat.succ_pos 2) q6 (c := 925 * t + 1903) (by ring)
  have q8 := prepend_eq (3) (Nat.succ_pos 2) q7 (c := 3025 * t + 6224) (by ring)
  have q9 := prepend_eq (3) (Nat.succ_pos 2) q8 (c := 10000 * t + 20575) (by ring)
  have q10 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q9 (c := 10000 * t ^ 2 + 33600 * t + 26799) (by ring)
  have q11 := prepend_eq (1) (Nat.succ_pos 0) q10 (c := 10000 * t ^ 2 + 43600 * t + 47374) (by ring)
  have q12 := prepend_eq (3) (Nat.succ_pos 2) q11 (c := (200 * t + 411) ^ 2) (by ring)
  have q13 := prepend_eq (6) (Nat.succ_pos 5) q12 (c := (500 * t + 1030) ^ 2) (by ring)
  exact ⟨by omega, by omega, s6.2.2.1, by rw [s6.2.2.2, q13.2.2.2]⟩

lemma aff5_mod125_30_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 500 = 30) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h530 : n = 530
  · subst h530; exact ⟨31, by decide, by decide, by decide, by have hs : cfLen 530 31 = 3 := S 30 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1))); have hq : cfLen 280900 961 = 6 := S 960 288 rfl (S 287 97 rfl (S 96 94 rfl (S 93 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))))); change cfLen 280900 961 = 2 * cfLen 530 31; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 500 * t + 1030 := ⟨(n - 1030) / 500, by omega⟩
  exact ⟨200 * t + 411, aff5_mod125_30 t⟩

lemma aff5_mod125_40 (t : ℕ) :
    1 ≤ (100 * t + 159) ∧ (100 * t + 159) ≤ (500 * t + 790) ∧ Nat.gcd (500 * t + 790) (100 * t + 159) = 1 ∧
    cfLen ((500 * t + 790) ^ 2) ((100 * t + 159) ^ 2) = 2 * cfLen (500 * t + 790) (100 * t + 159) := by
  have s0 := terminal (4) (by decide)
  have s1 := prepend_eq (1) (Nat.succ_pos 0) s0 (c := 5) (rfl)
  have s2 := prepend_eq (20 * t + 30) (Nat.add_pos_right _ (Nat.succ_pos 29)) s1 (c := 100 * t + 154) (by ring)
  have s3 := prepend_eq (1) (Nat.succ_pos 0) s2 (c := 100 * t + 159) (by ring)
  have s4 := prepend_eq (4) (Nat.succ_pos 3) s3 (c := 500 * t + 790) (by ring)
  have q0 := terminal (24) (by decide)
  have q1 := prepend_eq (1) (Nat.succ_pos 0) q0 (c := 25) (rfl)
  have q2 := prepend_eq (2 * t + 2) (Nat.add_pos_right _ (Nat.succ_pos 1)) q1 (c := 50 * t + 74) (by ring)
  have q3 := prepend_eq (4) (Nat.succ_pos 3) q2 (c := 200 * t + 321) (by ring)
  have q4 := prepend_eq (1) (Nat.succ_pos 0) q3 (c := 250 * t + 395) (by ring)
  have q5 := prepend_eq (3) (Nat.succ_pos 2) q4 (c := 950 * t + 1506) (by ring)
  have q6 := prepend_eq (5) (Nat.succ_pos 4) q5 (c := 5000 * t + 7925) (by ring)
  have q7 := prepend_eq (2 * t + 2) (Nat.add_pos_right _ (Nat.succ_pos 1)) q6 (c := 10000 * t ^ 2 + 26800 * t + 17356) (by ring)
  have q8 := prepend_eq (1) (Nat.succ_pos 0) q7 (c := (100 * t + 159) ^ 2) (by ring)
  have q9 := prepend_eq (24) (Nat.succ_pos 23) q8 (c := (500 * t + 790) ^ 2) (by ring)
  exact ⟨by omega, by omega, s4.2.2.1, by rw [s4.2.2.2, q9.2.2.2]⟩

lemma aff5_mod125_40_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 500 = 290) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h290 : n = 290
  · subst h290; exact ⟨39, by decide, by decide, by decide, by have hs : cfLen 290 39 = 5 := S 38 17 rfl (S 16 5 rfl (S 4 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1))))); have hq : cfLen 84100 1521 = 10 := S 1520 445 rfl (S 444 186 rfl (S 185 73 rfl (S 72 40 rfl (S 39 33 rfl (S 32 7 rfl (S 6 5 rfl (S 4 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))))); change cfLen 84100 1521 = 2 * cfLen 290 39; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 500 * t + 790 := ⟨(n - 790) / 500, by omega⟩
  exact ⟨100 * t + 159, aff5_mod125_40 t⟩

lemma aff5_mod125_43 (t : ℕ) :
    1 ≤ (500 * t + 913) ∧ (500 * t + 913) ≤ (500 * t + 918) ∧ Nat.gcd (500 * t + 918) (500 * t + 913) = 1 ∧
    cfLen ((500 * t + 918) ^ 2) ((500 * t + 913) ^ 2) = 2 * cfLen (500 * t + 918) (500 * t + 913) := by
  have s0 := terminal (2) (by decide)
  have s1 := prepend_eq (1) (Nat.succ_pos 0) s0 (c := 3) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 5) (rfl)
  have s3 := prepend_eq (100 * t + 182) (Nat.add_pos_right _ (Nat.succ_pos 181)) s2 (c := 500 * t + 913) (by ring)
  have s4 := prepend_eq (1) (Nat.succ_pos 0) s3 (c := 500 * t + 918) (by ring)
  have q0 := terminal (2) (by decide)
  have q1 := prepend_eq (8) (Nat.succ_pos 7) q0 (c := 17) (rfl)
  have q2 := prepend_eq (2) (Nat.succ_pos 1) q1 (c := 36) (rfl)
  have q3 := prepend_eq (2) (Nat.succ_pos 1) q2 (c := 89) (rfl)
  have q4 := prepend_eq (1) (Nat.succ_pos 0) q3 (c := 125) (rfl)
  have q5 := prepend_eq (2 * t + 2) (Nat.add_pos_right _ (Nat.succ_pos 1)) q4 (c := 250 * t + 339) (by ring)
  have q6 := prepend_eq (1) (Nat.succ_pos 0) q5 (c := 250 * t + 464) (by ring)
  have q7 := prepend_eq (19) (Nat.succ_pos 18) q6 (c := 5000 * t + 9155) (by ring)
  have q8 := prepend_eq (50 * t + 91) (Nat.add_pos_right _ (Nat.succ_pos 90)) q7 (c := (500 * t + 913) ^ 2) (by ring)
  have q9 := prepend_eq (1) (Nat.succ_pos 0) q8 (c := (500 * t + 918) ^ 2) (by ring)
  exact ⟨by omega, by omega, s4.2.2.1, by rw [s4.2.2.2, q9.2.2.2]⟩

lemma aff5_mod125_43_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 500 = 418) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h418 : n = 418
  · subst h418; exact ⟨3, by decide, by decide, by decide, by have hs : cfLen 418 3 = 2 := S 2 1 rfl (S 0 0 rfl (Z 1)); have hq : cfLen 174724 9 = 4 := S 8 7 rfl (S 6 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))); change cfLen 174724 9 = 2 * cfLen 418 3; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 500 * t + 918 := ⟨(n - 918) / 500, by omega⟩
  exact ⟨500 * t + 913, aff5_mod125_43 t⟩

lemma aff5_mod125_45 (t : ℕ) :
    1 ≤ (100 * t + 133) ∧ (100 * t + 133) ≤ (500 * t + 670) ∧ Nat.gcd (500 * t + 670) (100 * t + 133) = 1 ∧
    cfLen ((500 * t + 670) ^ 2) ((100 * t + 133) ^ 2) = 2 * cfLen (500 * t + 670) (100 * t + 133) := by
  have s0 := terminal (2) (by decide)
  have s1 := prepend_eq (1) (Nat.succ_pos 0) s0 (c := 3) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 5) (rfl)
  have s3 := prepend_eq (20 * t + 26) (Nat.add_pos_right _ (Nat.succ_pos 25)) s2 (c := 100 * t + 133) (by ring)
  have s4 := prepend_eq (5) (Nat.succ_pos 4) s3 (c := 500 * t + 670) (by ring)
  have q0 := terminal (2) (by decide)
  have q1 := prepend_eq (1) (Nat.succ_pos 0) q0 (c := 3) (rfl)
  have q2 := prepend_eq (1) (Nat.succ_pos 0) q1 (c := 5) (rfl)
  have q3 := prepend_eq (50 * t + 66) (Nat.add_pos_right _ (Nat.succ_pos 65)) q2 (c := 250 * t + 333) (by ring)
  have q4 := prepend_eq (6) (Nat.succ_pos 5) q3 (c := 1500 * t + 2003) (by ring)
  have q5 := prepend_eq (1) (Nat.succ_pos 0) q4 (c := 1750 * t + 2336) (by ring)
  have q6 := prepend_eq (1) (Nat.succ_pos 0) q5 (c := 3250 * t + 4339) (by ring)
  have q7 := prepend_eq (1) (Nat.succ_pos 0) q6 (c := 5000 * t + 6675) (by ring)
  have q8 := prepend_eq (2 * t + 2) (Nat.add_pos_right _ (Nat.succ_pos 1)) q7 (c := (100 * t + 133) ^ 2) (by ring)
  have q9 := prepend_eq (25) (Nat.succ_pos 24) q8 (c := (500 * t + 670) ^ 2) (by ring)
  exact ⟨by omega, by omega, s4.2.2.1, by rw [s4.2.2.2, q9.2.2.2]⟩

lemma aff5_mod125_45_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 500 = 170) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h170 : n = 170
  · subst h170; exact ⟨9, by decide, by decide, by decide, by have hs : cfLen 170 9 = 3 := S 8 8 rfl (S 7 1 rfl (S 0 0 rfl (Z 1))); have hq : cfLen 28900 81 = 6 := S 80 64 rfl (S 63 17 rfl (S 16 13 rfl (S 12 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1)))))); change cfLen 28900 81 = 2 * cfLen 170 9; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 500 * t + 670 := ⟨(n - 670) / 500, by omega⟩
  exact ⟨100 * t + 133, aff5_mod125_45 t⟩

lemma aff5_mod125_63 (t : ℕ) :
    1 ≤ (500 * t + 933) ∧ (500 * t + 933) ≤ (500 * t + 938) ∧ Nat.gcd (500 * t + 938) (500 * t + 933) = 1 ∧
    cfLen ((500 * t + 938) ^ 2) ((500 * t + 933) ^ 2) = 2 * cfLen (500 * t + 938) (500 * t + 933) := by
  have s0 := terminal (2) (by decide)
  have s1 := prepend_eq (1) (Nat.succ_pos 0) s0 (c := 3) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 5) (rfl)
  have s3 := prepend_eq (100 * t + 186) (Nat.add_pos_right _ (Nat.succ_pos 185)) s2 (c := 500 * t + 933) (by ring)
  have s4 := prepend_eq (1) (Nat.succ_pos 0) s3 (c := 500 * t + 938) (by ring)
  have q0 := terminal (5) (by decide)
  have q1 := prepend_eq (4) (Nat.succ_pos 3) q0 (c := 21) (rfl)
  have q2 := prepend_eq (1) (Nat.succ_pos 0) q1 (c := 26) (rfl)
  have q3 := prepend_eq (3) (Nat.succ_pos 2) q2 (c := 99) (rfl)
  have q4 := prepend_eq (1) (Nat.succ_pos 0) q3 (c := 125) (rfl)
  have q5 := prepend_eq (2 * t + 2) (Nat.add_pos_right _ (Nat.succ_pos 1)) q4 (c := 250 * t + 349) (by ring)
  have q6 := prepend_eq (1) (Nat.succ_pos 0) q5 (c := 250 * t + 474) (by ring)
  have q7 := prepend_eq (19) (Nat.succ_pos 18) q6 (c := 5000 * t + 9355) (by ring)
  have q8 := prepend_eq (50 * t + 93) (Nat.add_pos_right _ (Nat.succ_pos 92)) q7 (c := (500 * t + 933) ^ 2) (by ring)
  have q9 := prepend_eq (1) (Nat.succ_pos 0) q8 (c := (500 * t + 938) ^ 2) (by ring)
  exact ⟨by omega, by omega, s4.2.2.1, by rw [s4.2.2.2, q9.2.2.2]⟩

lemma aff5_mod125_63_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 500 = 438) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h438 : n = 438
  · subst h438; exact ⟨17, by decide, by decide, by decide, by have hs : cfLen 438 17 = 4 := S 16 13 rfl (S 12 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1)))); have hq : cfLen 191844 289 = 8 := S 288 237 rfl (S 236 52 rfl (S 51 29 rfl (S 28 23 rfl (S 22 6 rfl (S 5 5 rfl (S 4 1 rfl (S 0 0 rfl (Z 1)))))))); change cfLen 191844 289 = 2 * cfLen 438 17; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 500 * t + 938 := ⟨(n - 938) / 500, by omega⟩
  exact ⟨500 * t + 933, aff5_mod125_63 t⟩

lemma aff5_mod125_78 (t : ℕ) :
    1 ≤ (500 * t + 573) ∧ (500 * t + 573) ≤ (500 * t + 578) ∧ Nat.gcd (500 * t + 578) (500 * t + 573) = 1 ∧
    cfLen ((500 * t + 578) ^ 2) ((500 * t + 573) ^ 2) = 2 * cfLen (500 * t + 578) (500 * t + 573) := by
  have s0 := terminal (2) (by decide)
  have s1 := prepend_eq (1) (Nat.succ_pos 0) s0 (c := 3) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 5) (rfl)
  have s3 := prepend_eq (100 * t + 114) (Nat.add_pos_right _ (Nat.succ_pos 113)) s2 (c := 500 * t + 573) (by ring)
  have s4 := prepend_eq (1) (Nat.succ_pos 0) s3 (c := 500 * t + 578) (by ring)
  have q0 := terminal (2) (by decide)
  have q1 := prepend_eq (3) (Nat.succ_pos 2) q0 (c := 7) (rfl)
  have q2 := prepend_eq (5) (Nat.succ_pos 4) q1 (c := 37) (rfl)
  have q3 := prepend_eq (1) (Nat.succ_pos 0) q2 (c := 44) (rfl)
  have q4 := prepend_eq (2) (Nat.succ_pos 1) q3 (c := 125) (rfl)
  have q5 := prepend_eq (2 * t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q4 (c := 250 * t + 169) (by ring)
  have q6 := prepend_eq (1) (Nat.succ_pos 0) q5 (c := 250 * t + 294) (by ring)
  have q7 := prepend_eq (19) (Nat.succ_pos 18) q6 (c := 5000 * t + 5755) (by ring)
  have q8 := prepend_eq (50 * t + 57) (Nat.add_pos_right _ (Nat.succ_pos 56)) q7 (c := (500 * t + 573) ^ 2) (by ring)
  have q9 := prepend_eq (1) (Nat.succ_pos 0) q8 (c := (500 * t + 578) ^ 2) (by ring)
  exact ⟨by omega, by omega, s4.2.2.1, by rw [s4.2.2.2, q9.2.2.2]⟩

lemma aff5_mod125_78_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 500 = 78) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h78 : n = 78
  · subst h78; exact ⟨37, by decide, by decide, by decide, by have hs : cfLen 78 37 = 3 := S 36 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1))); have hq : cfLen 6084 1369 = 6 := S 1368 608 rfl (S 607 153 rfl (S 152 149 rfl (S 148 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1)))))); change cfLen 6084 1369 = 2 * cfLen 78 37; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 500 * t + 578 := ⟨(n - 578) / 500, by omega⟩
  exact ⟨500 * t + 573, aff5_mod125_78 t⟩

lemma aff5_mod125_80 (t : ℕ) :
    1 ≤ (100 * t + 167) ∧ (100 * t + 167) ≤ (500 * t + 830) ∧ Nat.gcd (500 * t + 830) (100 * t + 167) = 1 ∧
    cfLen ((500 * t + 830) ^ 2) ((100 * t + 167) ^ 2) = 2 * cfLen (500 * t + 830) (100 * t + 167) := by
  have s0 := terminal (2) (by decide)
  have s1 := prepend_eq (2) (Nat.succ_pos 1) s0 (c := 5) (rfl)
  have s2 := prepend_eq (20 * t + 32) (Nat.add_pos_right _ (Nat.succ_pos 31)) s1 (c := 100 * t + 162) (by ring)
  have s3 := prepend_eq (1) (Nat.succ_pos 0) s2 (c := 100 * t + 167) (by ring)
  have s4 := prepend_eq (4) (Nat.succ_pos 3) s3 (c := 500 * t + 830) (by ring)
  have q0 := terminal (2) (by decide)
  have q1 := prepend_eq (2) (Nat.succ_pos 1) q0 (c := 5) (rfl)
  have q2 := prepend_eq (50 * t + 82) (Nat.add_pos_right _ (Nat.succ_pos 81)) q1 (c := 250 * t + 412) (by ring)
  have q3 := prepend_eq (1) (Nat.succ_pos 0) q2 (c := 250 * t + 417) (by ring)
  have q4 := prepend_eq (5) (Nat.succ_pos 4) q3 (c := 1500 * t + 2497) (by ring)
  have q5 := prepend_eq (1) (Nat.succ_pos 0) q4 (c := 1750 * t + 2914) (by ring)
  have q6 := prepend_eq (2) (Nat.succ_pos 1) q5 (c := 5000 * t + 8325) (by ring)
  have q7 := prepend_eq (2 * t + 2) (Nat.add_pos_right _ (Nat.succ_pos 1)) q6 (c := 10000 * t ^ 2 + 28400 * t + 19564) (by ring)
  have q8 := prepend_eq (1) (Nat.succ_pos 0) q7 (c := (100 * t + 167) ^ 2) (by ring)
  have q9 := prepend_eq (24) (Nat.succ_pos 23) q8 (c := (500 * t + 830) ^ 2) (by ring)
  exact ⟨by omega, by omega, s4.2.2.1, by rw [s4.2.2.2, q9.2.2.2]⟩

lemma aff5_mod125_80_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 500 = 330) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h330 : n = 330
  · subst h330; exact ⟨23, by decide, by decide, by decide, by have hs : cfLen 330 23 = 4 := S 22 8 rfl (S 7 7 rfl (S 6 1 rfl (S 0 0 rfl (Z 1)))); have hq : cfLen 108900 529 = 8 := S 528 455 rfl (S 454 74 rfl (S 73 11 rfl (S 10 8 rfl (S 7 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))); change cfLen 108900 529 = 2 * cfLen 330 23; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 500 * t + 830 := ⟨(n - 830) / 500, by omega⟩
  exact ⟨100 * t + 167, aff5_mod125_80 t⟩

lemma aff5_mod125_83 (t : ℕ) :
    1 ≤ (500 * t + 953) ∧ (500 * t + 953) ≤ (500 * t + 958) ∧ Nat.gcd (500 * t + 958) (500 * t + 953) = 1 ∧
    cfLen ((500 * t + 958) ^ 2) ((500 * t + 953) ^ 2) = 2 * cfLen (500 * t + 958) (500 * t + 953) := by
  have s0 := terminal (2) (by decide)
  have s1 := prepend_eq (1) (Nat.succ_pos 0) s0 (c := 3) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 5) (rfl)
  have s3 := prepend_eq (100 * t + 190) (Nat.add_pos_right _ (Nat.succ_pos 189)) s2 (c := 500 * t + 953) (by ring)
  have s4 := prepend_eq (1) (Nat.succ_pos 0) s3 (c := 500 * t + 958) (by ring)
  have q0 := terminal (3) (by decide)
  have q1 := prepend_eq (4) (Nat.succ_pos 3) q0 (c := 13) (rfl)
  have q2 := prepend_eq (1) (Nat.succ_pos 0) q1 (c := 16) (rfl)
  have q3 := prepend_eq (6) (Nat.succ_pos 5) q2 (c := 109) (rfl)
  have q4 := prepend_eq (1) (Nat.succ_pos 0) q3 (c := 125) (rfl)
  have q5 := prepend_eq (2 * t + 2) (Nat.add_pos_right _ (Nat.succ_pos 1)) q4 (c := 250 * t + 359) (by ring)
  have q6 := prepend_eq (1) (Nat.succ_pos 0) q5 (c := 250 * t + 484) (by ring)
  have q7 := prepend_eq (19) (Nat.succ_pos 18) q6 (c := 5000 * t + 9555) (by ring)
  have q8 := prepend_eq (50 * t + 95) (Nat.add_pos_right _ (Nat.succ_pos 94)) q7 (c := (500 * t + 953) ^ 2) (by ring)
  have q9 := prepend_eq (1) (Nat.succ_pos 0) q8 (c := (500 * t + 958) ^ 2) (by ring)
  exact ⟨by omega, by omega, s4.2.2.1, by rw [s4.2.2.2, q9.2.2.2]⟩

lemma aff5_mod125_83_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 500 = 458) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h458 : n = 458
  · subst h458; exact ⟨9, by decide, by decide, by decide, by have hs : cfLen 458 9 = 3 := S 8 8 rfl (S 7 1 rfl (S 0 0 rfl (Z 1))); have hq : cfLen 209764 81 = 6 := S 80 55 rfl (S 54 26 rfl (S 25 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))); change cfLen 209764 81 = 2 * cfLen 458 9; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 500 * t + 958 := ⟨(n - 958) / 500, by omega⟩
  exact ⟨500 * t + 953, aff5_mod125_83 t⟩

lemma aff5_mod125_85 (t : ℕ) :
    1 ≤ (100 * t + 143) ∧ (100 * t + 143) ≤ (500 * t + 710) ∧ Nat.gcd (500 * t + 710) (100 * t + 143) = 1 ∧
    cfLen ((500 * t + 710) ^ 2) ((100 * t + 143) ^ 2) = 2 * cfLen (500 * t + 710) (100 * t + 143) := by
  have s0 := terminal (2) (by decide)
  have s1 := prepend_eq (1) (Nat.succ_pos 0) s0 (c := 3) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 5) (rfl)
  have s3 := prepend_eq (20 * t + 27) (Nat.add_pos_right _ (Nat.succ_pos 26)) s2 (c := 100 * t + 138) (by ring)
  have s4 := prepend_eq (1) (Nat.succ_pos 0) s3 (c := 100 * t + 143) (by ring)
  have s5 := prepend_eq (4) (Nat.succ_pos 3) s4 (c := 500 * t + 710) (by ring)
  have q0 := terminal (2) (by decide)
  have q1 := prepend_eq (12) (Nat.succ_pos 11) q0 (c := 25) (rfl)
  have q2 := prepend_eq (2 * t + 2) (Nat.add_pos_right _ (Nat.succ_pos 1)) q1 (c := 50 * t + 52) (by ring)
  have q3 := prepend_eq (1) (Nat.succ_pos 0) q2 (c := 50 * t + 77) (by ring)
  have q4 := prepend_eq (3) (Nat.succ_pos 2) q3 (c := 200 * t + 283) (by ring)
  have q5 := prepend_eq (2) (Nat.succ_pos 1) q4 (c := 450 * t + 643) (by ring)
  have q6 := prepend_eq (1) (Nat.succ_pos 0) q5 (c := 650 * t + 926) (by ring)
  have q7 := prepend_eq (6) (Nat.succ_pos 5) q6 (c := 4350 * t + 6199) (by ring)
  have q8 := prepend_eq (1) (Nat.succ_pos 0) q7 (c := 5000 * t + 7125) (by ring)
  have q9 := prepend_eq (2 * t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q8 (c := 10000 * t ^ 2 + 23600 * t + 13324) (by ring)
  have q10 := prepend_eq (1) (Nat.succ_pos 0) q9 (c := (100 * t + 143) ^ 2) (by ring)
  have q11 := prepend_eq (24) (Nat.succ_pos 23) q10 (c := (500 * t + 710) ^ 2) (by ring)
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

lemma aff5_mod125_85_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 500 = 210) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h210 : n = 210
  · subst h210; exact ⟨13, by decide, by decide, by decide, by have hs : cfLen 210 13 = 3 := S 12 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1))); have hq : cfLen 44100 169 = 6 := S 168 160 rfl (S 159 9 rfl (S 8 7 rfl (S 6 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))); change cfLen 44100 169 = 2 * cfLen 210 13; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 500 * t + 710 := ⟨(n - 710) / 500, by omega⟩
  exact ⟨100 * t + 143, aff5_mod125_85 t⟩

lemma aff5_mod125_93 (t : ℕ) :
    1 ≤ (500 * t + 713) ∧ (500 * t + 713) ≤ (500 * t + 718) ∧ Nat.gcd (500 * t + 718) (500 * t + 713) = 1 ∧
    cfLen ((500 * t + 718) ^ 2) ((500 * t + 713) ^ 2) = 2 * cfLen (500 * t + 718) (500 * t + 713) := by
  have s0 := terminal (2) (by decide)
  have s1 := prepend_eq (1) (Nat.succ_pos 0) s0 (c := 3) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 5) (rfl)
  have s3 := prepend_eq (100 * t + 142) (Nat.add_pos_right _ (Nat.succ_pos 141)) s2 (c := 500 * t + 713) (by ring)
  have s4 := prepend_eq (1) (Nat.succ_pos 0) s3 (c := 500 * t + 718) (by ring)
  have q0 := terminal (3) (by decide)
  have q1 := prepend_eq (1) (Nat.succ_pos 0) q0 (c := 4) (rfl)
  have q2 := prepend_eq (2) (Nat.succ_pos 1) q1 (c := 11) (rfl)
  have q3 := prepend_eq (10) (Nat.succ_pos 9) q2 (c := 114) (rfl)
  have q4 := prepend_eq (1) (Nat.succ_pos 0) q3 (c := 125) (rfl)
  have q5 := prepend_eq (2 * t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q4 (c := 250 * t + 239) (by ring)
  have q6 := prepend_eq (1) (Nat.succ_pos 0) q5 (c := 250 * t + 364) (by ring)
  have q7 := prepend_eq (19) (Nat.succ_pos 18) q6 (c := 5000 * t + 7155) (by ring)
  have q8 := prepend_eq (50 * t + 71) (Nat.add_pos_right _ (Nat.succ_pos 70)) q7 (c := (500 * t + 713) ^ 2) (by ring)
  have q9 := prepend_eq (1) (Nat.succ_pos 0) q8 (c := (500 * t + 718) ^ 2) (by ring)
  exact ⟨by omega, by omega, s4.2.2.1, by rw [s4.2.2.2, q9.2.2.2]⟩

lemma aff5_mod125_93_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 500 = 218) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h218 : n = 218
  · subst h218; exact ⟨7, by decide, by decide, by decide, by have hs : cfLen 218 7 = 2 := S 6 1 rfl (S 0 0 rfl (Z 1)); have hq : cfLen 47524 49 = 4 := S 48 43 rfl (S 42 6 rfl (S 5 1 rfl (S 0 0 rfl (Z 1)))); change cfLen 47524 49 = 2 * cfLen 218 7; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 500 * t + 718 := ⟨(n - 718) / 500, by omega⟩
  exact ⟨500 * t + 713, aff5_mod125_93 t⟩

lemma aff5_mod125_98 (t : ℕ) :
    1 ≤ (500 * t + 593) ∧ (500 * t + 593) ≤ (500 * t + 598) ∧ Nat.gcd (500 * t + 598) (500 * t + 593) = 1 ∧
    cfLen ((500 * t + 598) ^ 2) ((500 * t + 593) ^ 2) = 2 * cfLen (500 * t + 598) (500 * t + 593) := by
  have s0 := terminal (2) (by decide)
  have s1 := prepend_eq (1) (Nat.succ_pos 0) s0 (c := 3) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 5) (rfl)
  have s3 := prepend_eq (100 * t + 118) (Nat.add_pos_right _ (Nat.succ_pos 117)) s2 (c := 500 * t + 593) (by ring)
  have s4 := prepend_eq (1) (Nat.succ_pos 0) s3 (c := 500 * t + 598) (by ring)
  have q0 := terminal (2) (by decide)
  have q1 := prepend_eq (1) (Nat.succ_pos 0) q0 (c := 3) (rfl)
  have q2 := prepend_eq (5) (Nat.succ_pos 4) q1 (c := 17) (rfl)
  have q3 := prepend_eq (3) (Nat.succ_pos 2) q2 (c := 54) (rfl)
  have q4 := prepend_eq (2) (Nat.succ_pos 1) q3 (c := 125) (rfl)
  have q5 := prepend_eq (2 * t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q4 (c := 250 * t + 179) (by ring)
  have q6 := prepend_eq (1) (Nat.succ_pos 0) q5 (c := 250 * t + 304) (by ring)
  have q7 := prepend_eq (19) (Nat.succ_pos 18) q6 (c := 5000 * t + 5955) (by ring)
  have q8 := prepend_eq (50 * t + 59) (Nat.add_pos_right _ (Nat.succ_pos 58)) q7 (c := (500 * t + 593) ^ 2) (by ring)
  have q9 := prepend_eq (1) (Nat.succ_pos 0) q8 (c := (500 * t + 598) ^ 2) (by ring)
  exact ⟨by omega, by omega, s4.2.2.1, by rw [s4.2.2.2, q9.2.2.2]⟩

lemma aff5_mod125_98_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 500 = 98) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h98 : n = 98
  · subst h98; exact ⟨9, by decide, by decide, by decide, by have hs : cfLen 98 9 = 3 := S 8 8 rfl (S 7 1 rfl (S 0 0 rfl (Z 1))); have hq : cfLen 9604 81 = 6 := S 80 46 rfl (S 45 35 rfl (S 34 11 rfl (S 10 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))); change cfLen 9604 81 = 2 * cfLen 98 9; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 500 * t + 598 := ⟨(n - 598) / 500, by omega⟩
  exact ⟨500 * t + 593, aff5_mod125_98 t⟩

lemma aff5_mod125_110 (t : ℕ) :
    1 ≤ (100 * t + 123) ∧ (100 * t + 123) ≤ (500 * t + 610) ∧ Nat.gcd (500 * t + 610) (100 * t + 123) = 1 ∧
    cfLen ((500 * t + 610) ^ 2) ((100 * t + 123) ^ 2) = 2 * cfLen (500 * t + 610) (100 * t + 123) := by
  have s0 := terminal (2) (by decide)
  have s1 := prepend_eq (1) (Nat.succ_pos 0) s0 (c := 3) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 5) (rfl)
  have s3 := prepend_eq (20 * t + 23) (Nat.add_pos_right _ (Nat.succ_pos 22)) s2 (c := 100 * t + 118) (by ring)
  have s4 := prepend_eq (1) (Nat.succ_pos 0) s3 (c := 100 * t + 123) (by ring)
  have s5 := prepend_eq (4) (Nat.succ_pos 3) s4 (c := 500 * t + 610) (by ring)
  have q0 := terminal (3) (by decide)
  have q1 := prepend_eq (1) (Nat.succ_pos 0) q0 (c := 4) (rfl)
  have q2 := prepend_eq (1) (Nat.succ_pos 0) q1 (c := 7) (rfl)
  have q3 := prepend_eq (3) (Nat.succ_pos 2) q2 (c := 25) (rfl)
  have q4 := prepend_eq (2 * t + 2) (Nat.add_pos_right _ (Nat.succ_pos 1)) q3 (c := 50 * t + 57) (by ring)
  have q5 := prepend_eq (5) (Nat.succ_pos 4) q4 (c := 250 * t + 310) (by ring)
  have q6 := prepend_eq (1) (Nat.succ_pos 0) q5 (c := 300 * t + 367) (by ring)
  have q7 := prepend_eq (7) (Nat.succ_pos 6) q6 (c := 2350 * t + 2879) (by ring)
  have q8 := prepend_eq (2) (Nat.succ_pos 1) q7 (c := 5000 * t + 6125) (by ring)
  have q9 := prepend_eq (2 * t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q8 (c := 10000 * t ^ 2 + 19600 * t + 9004) (by ring)
  have q10 := prepend_eq (1) (Nat.succ_pos 0) q9 (c := (100 * t + 123) ^ 2) (by ring)
  have q11 := prepend_eq (24) (Nat.succ_pos 23) q10 (c := (500 * t + 610) ^ 2) (by ring)
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

lemma aff5_mod125_110_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 500 = 110) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h110 : n = 110
  · subst h110; exact ⟨13, by decide, by decide, by decide, by have hs : cfLen 110 13 = 3 := S 12 6 rfl (S 5 1 rfl (S 0 0 rfl (Z 1))); have hq : cfLen 12100 169 = 6 := S 168 101 rfl (S 100 68 rfl (S 67 33 rfl (S 32 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))); change cfLen 12100 169 = 2 * cfLen 110 13; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 500 * t + 610 := ⟨(n - 610) / 500, by omega⟩
  exact ⟨100 * t + 123, aff5_mod125_110 t⟩

lemma aff5_mod125_120 (t : ℕ) :
    1 ≤ (200 * t + 349) ∧ (200 * t + 349) ≤ (500 * t + 870) ∧ Nat.gcd (500 * t + 870) (200 * t + 349) = 1 ∧
    cfLen ((500 * t + 870) ^ 2) ((200 * t + 349) ^ 2) = 2 * cfLen (500 * t + 870) (200 * t + 349) := by
  have s0 := terminal (2) (by decide)
  have s1 := prepend_eq (2) (Nat.succ_pos 1) s0 (c := 5) (rfl)
  have s2 := prepend_eq (20 * t + 34) (Nat.add_pos_right _ (Nat.succ_pos 33)) s1 (c := 100 * t + 172) (by ring)
  have s3 := prepend_eq (2) (Nat.succ_pos 1) s2 (c := 200 * t + 349) (by ring)
  have s4 := prepend_eq (2) (Nat.succ_pos 1) s3 (c := 500 * t + 870) (by ring)
  have q0 := terminal (6) (by decide)
  have q1 := prepend_eq (4) (Nat.succ_pos 3) q0 (c := 25) (rfl)
  have q2 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q1 (c := 25 * t + 31) (by ring)
  have q3 := prepend_eq (1) (Nat.succ_pos 0) q2 (c := 25 * t + 56) (by ring)
  have q4 := prepend_eq (1) (Nat.succ_pos 0) q3 (c := 50 * t + 87) (by ring)
  have q5 := prepend_eq (99) (Nat.succ_pos 98) q4 (c := 4975 * t + 8669) (by ring)
  have q6 := prepend_eq (2) (Nat.succ_pos 1) q5 (c := 10000 * t + 17425) (by ring)
  have q7 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q6 (c := 10000 * t ^ 2 + 32400 * t + 26094) (by ring)
  have q8 := prepend_eq (4) (Nat.succ_pos 3) q7 (c := (200 * t + 349) ^ 2) (by ring)
  have q9 := prepend_eq (6) (Nat.succ_pos 5) q8 (c := (500 * t + 870) ^ 2) (by ring)
  exact ⟨by omega, by omega, s4.2.2.1, by rw [s4.2.2.2, q9.2.2.2]⟩

lemma aff5_mod125_120_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 500 = 370) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h370 : n = 370
  · subst h370; exact ⟨17, by decide, by decide, by decide, by have hs : cfLen 370 17 = 4 := S 16 13 rfl (S 12 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1)))); have hq : cfLen 136900 289 = 8 := S 288 203 rfl (S 202 86 rfl (S 85 31 rfl (S 30 24 rfl (S 23 7 rfl (S 6 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))))))); change cfLen 136900 289 = 2 * cfLen 370 17; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 500 * t + 870 := ⟨(n - 870) / 500, by omega⟩
  exact ⟨200 * t + 349, aff5_mod125_120 t⟩

lemma aff7_mod343_5 (t : ℕ) :
    1 ≤ (1372 * t + 1027) ∧ (1372 * t + 1027) ≤ (1372 * t + 1034) ∧ Nat.gcd (1372 * t + 1034) (1372 * t + 1027) = 1 ∧
    cfLen ((1372 * t + 1034) ^ 2) ((1372 * t + 1027) ^ 2) = 2 * cfLen (1372 * t + 1034) (1372 * t + 1027) := by
  have s0 := terminal (2) (by decide)
  have s1 := prepend_eq (2) (Nat.succ_pos 1) s0 (c := 5) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 7) (rfl)
  have s3 := prepend_eq (196 * t + 146) (Nat.add_pos_right _ (Nat.succ_pos 145)) s2 (c := 1372 * t + 1027) (by ring)
  have s4 := prepend_eq (1) (Nat.succ_pos 0) s3 (c := 1372 * t + 1034) (by ring)
  have q0 := terminal (4) (by decide)
  have q1 := prepend_eq (7) (Nat.succ_pos 6) q0 (c := 29) (rfl)
  have q2 := prepend_eq (1) (Nat.succ_pos 0) q1 (c := 33) (rfl)
  have q3 := prepend_eq (1) (Nat.succ_pos 0) q2 (c := 62) (rfl)
  have q4 := prepend_eq (5) (Nat.succ_pos 4) q3 (c := 343) (rfl)
  have q5 := prepend_eq (2 * t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q4 (c := 686 * t + 405) (by ring)
  have q6 := prepend_eq (3) (Nat.succ_pos 2) q5 (c := 2058 * t + 1558) (by ring)
  have q7 := prepend_eq (9) (Nat.succ_pos 8) q6 (c := 19208 * t + 14427) (by ring)
  have q8 := prepend_eq (98 * t + 73) (Nat.add_pos_right _ (Nat.succ_pos 72)) q7 (c := (1372 * t + 1027) ^ 2) (by ring)
  have q9 := prepend_eq (1) (Nat.succ_pos 0) q8 (c := (1372 * t + 1034) ^ 2) (by ring)
  exact ⟨by omega, by omega, s4.2.2.1, by rw [s4.2.2.2, q9.2.2.2]⟩

lemma aff7_mod343_5_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 1372 = 1034) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  obtain ⟨t, rfl⟩ : ∃ t, n = 1372 * t + 1034 := ⟨(n - 1034) / 1372, by omega⟩
  exact ⟨1372 * t + 1027, aff7_mod343_5 t⟩

lemma aff7_mod343_10 (t : ℕ) :
    1 ≤ (1372 * t + 1375) ∧ (1372 * t + 1375) ≤ (1372 * t + 1382) ∧ Nat.gcd (1372 * t + 1382) (1372 * t + 1375) = 1 ∧
    cfLen ((1372 * t + 1382) ^ 2) ((1372 * t + 1375) ^ 2) = 2 * cfLen (1372 * t + 1382) (1372 * t + 1375) := by
  have s0 := terminal (3) (by decide)
  have s1 := prepend_eq (2) (Nat.succ_pos 1) s0 (c := 7) (rfl)
  have s2 := prepend_eq (196 * t + 196) (Nat.add_pos_right _ (Nat.succ_pos 195)) s1 (c := 1372 * t + 1375) (by ring)
  have s3 := prepend_eq (1) (Nat.succ_pos 0) s2 (c := 1372 * t + 1382) (by ring)
  have q0 := terminal (9) (by decide)
  have q1 := prepend_eq (37) (Nat.succ_pos 36) q0 (c := 334) (rfl)
  have q2 := prepend_eq (1) (Nat.succ_pos 0) q1 (c := 343) (rfl)
  have q3 := prepend_eq (2 * t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q2 (c := 686 * t + 677) (by ring)
  have q4 := prepend_eq (27) (Nat.succ_pos 26) q3 (c := 18522 * t + 18622) (by ring)
  have q5 := prepend_eq (1) (Nat.succ_pos 0) q4 (c := 19208 * t + 19299) (by ring)
  have q6 := prepend_eq (98 * t + 97) (Nat.add_pos_right _ (Nat.succ_pos 96)) q5 (c := (1372 * t + 1375) ^ 2) (by ring)
  have q7 := prepend_eq (1) (Nat.succ_pos 0) q6 (c := (1372 * t + 1382) ^ 2) (by ring)
  exact ⟨by omega, by omega, s3.2.2.1, by rw [s3.2.2.2, q7.2.2.2]⟩

lemma aff7_mod343_10_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 1372 = 10) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  obtain ⟨t, rfl⟩ : ∃ t, n = 1372 * t + 1382 := ⟨(n - 1382) / 1372, by omega⟩
  exact ⟨1372 * t + 1375, aff7_mod343_10 t⟩

lemma aff7_mod343_12 (t : ℕ) :
    1 ≤ (1372 * t + 2063) ∧ (1372 * t + 2063) ≤ (1372 * t + 2070) ∧ Nat.gcd (1372 * t + 2070) (1372 * t + 2063) = 1 ∧
    cfLen ((1372 * t + 2070) ^ 2) ((1372 * t + 2063) ^ 2) = 2 * cfLen (1372 * t + 2070) (1372 * t + 2063) := by
  have s0 := terminal (2) (by decide)
  have s1 := prepend_eq (2) (Nat.succ_pos 1) s0 (c := 5) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 7) (rfl)
  have s3 := prepend_eq (196 * t + 294) (Nat.add_pos_right _ (Nat.succ_pos 293)) s2 (c := 1372 * t + 2063) (by ring)
  have s4 := prepend_eq (1) (Nat.succ_pos 0) s3 (c := 1372 * t + 2070) (by ring)
  have q0 := terminal (6) (by decide)
  have q1 := prepend_eq (4) (Nat.succ_pos 3) q0 (c := 25) (rfl)
  have q2 := prepend_eq (4) (Nat.succ_pos 3) q1 (c := 106) (rfl)
  have q3 := prepend_eq (2) (Nat.succ_pos 1) q2 (c := 237) (rfl)
  have q4 := prepend_eq (1) (Nat.succ_pos 0) q3 (c := 343) (rfl)
  have q5 := prepend_eq (2 * t + 2) (Nat.add_pos_right _ (Nat.succ_pos 1)) q4 (c := 686 * t + 923) (by ring)
  have q6 := prepend_eq (3) (Nat.succ_pos 2) q5 (c := 2058 * t + 3112) (by ring)
  have q7 := prepend_eq (9) (Nat.succ_pos 8) q6 (c := 19208 * t + 28931) (by ring)
  have q8 := prepend_eq (98 * t + 147) (Nat.add_pos_right _ (Nat.succ_pos 146)) q7 (c := (1372 * t + 2063) ^ 2) (by ring)
  have q9 := prepend_eq (1) (Nat.succ_pos 0) q8 (c := (1372 * t + 2070) ^ 2) (by ring)
  exact ⟨by omega, by omega, s4.2.2.1, by rw [s4.2.2.2, q9.2.2.2]⟩

lemma aff7_mod343_12_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 1372 = 698) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h698 : n = 698
  · subst h698; exact ⟨11, by decide, by decide, by decide, by have hs : cfLen 698 11 = 3 := S 10 5 rfl (S 4 1 rfl (S 0 0 rfl (Z 1))); have hq : cfLen 487204 121 = 6 := S 120 58 rfl (S 57 5 rfl (S 4 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))); change cfLen 487204 121 = 2 * cfLen 698 11; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 1372 * t + 2070 := ⟨(n - 2070) / 1372, by omega⟩
  exact ⟨1372 * t + 2063, aff7_mod343_12 t⟩

lemma aff7_mod343_14 (t : ℕ) :
    1 ≤ (196 * t + 197) ∧ (196 * t + 197) ≤ (1372 * t + 1386) ∧ Nat.gcd (1372 * t + 1386) (196 * t + 197) = 1 ∧
    cfLen ((1372 * t + 1386) ^ 2) ((196 * t + 197) ^ 2) = 2 * cfLen (1372 * t + 1386) (196 * t + 197) := by
  have s0 := terminal (7) (by decide)
  have s1 := prepend_eq (28 * t + 28) (Nat.add_pos_right _ (Nat.succ_pos 27)) s0 (c := 196 * t + 197) (by ring)
  have s2 := prepend_eq (7) (Nat.succ_pos 6) s1 (c := 1372 * t + 1386) (by ring)
  have q0 := terminal (49) (by decide)
  have q1 := prepend_eq (2 * t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q0 (c := 98 * t + 50) (by ring)
  have q2 := prepend_eq (1) (Nat.succ_pos 0) q1 (c := 98 * t + 99) (by ring)
  have q3 := prepend_eq (195) (Nat.succ_pos 194) q2 (c := 19208 * t + 19355) (by ring)
  have q4 := prepend_eq (2 * t + 2) (Nat.add_pos_right _ (Nat.succ_pos 1)) q3 (c := (196 * t + 197) ^ 2) (by ring)
  have q5 := prepend_eq (49) (Nat.succ_pos 48) q4 (c := (1372 * t + 1386) ^ 2) (by ring)
  exact ⟨by omega, by omega, s2.2.2.1, by rw [s2.2.2.2, q5.2.2.2]⟩

lemma aff7_mod343_14_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 1372 = 14) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  obtain ⟨t, rfl⟩ : ∃ t, n = 1372 * t + 1386 := ⟨(n - 1386) / 1372, by omega⟩
  exact ⟨196 * t + 197, aff7_mod343_14 t⟩

lemma aff7_mod343_17 (t : ℕ) :
    1 ≤ (1372 * t + 1039) ∧ (1372 * t + 1039) ≤ (1372 * t + 1046) ∧ Nat.gcd (1372 * t + 1046) (1372 * t + 1039) = 1 ∧
    cfLen ((1372 * t + 1046) ^ 2) ((1372 * t + 1039) ^ 2) = 2 * cfLen (1372 * t + 1046) (1372 * t + 1039) := by
  have s0 := terminal (3) (by decide)
  have s1 := prepend_eq (2) (Nat.succ_pos 1) s0 (c := 7) (rfl)
  have s2 := prepend_eq (196 * t + 148) (Nat.add_pos_right _ (Nat.succ_pos 147)) s1 (c := 1372 * t + 1039) (by ring)
  have s3 := prepend_eq (1) (Nat.succ_pos 0) s2 (c := 1372 * t + 1046) (by ring)
  have q0 := terminal (11) (by decide)
  have q1 := prepend_eq (15) (Nat.succ_pos 14) q0 (c := 166) (rfl)
  have q2 := prepend_eq (2) (Nat.succ_pos 1) q1 (c := 343) (rfl)
  have q3 := prepend_eq (2 * t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q2 (c := 686 * t + 509) (by ring)
  have q4 := prepend_eq (27) (Nat.succ_pos 26) q3 (c := 18522 * t + 14086) (by ring)
  have q5 := prepend_eq (1) (Nat.succ_pos 0) q4 (c := 19208 * t + 14595) (by ring)
  have q6 := prepend_eq (98 * t + 73) (Nat.add_pos_right _ (Nat.succ_pos 72)) q5 (c := (1372 * t + 1039) ^ 2) (by ring)
  have q7 := prepend_eq (1) (Nat.succ_pos 0) q6 (c := (1372 * t + 1046) ^ 2) (by ring)
  exact ⟨by omega, by omega, s3.2.2.1, by rw [s3.2.2.2, q7.2.2.2]⟩

lemma aff7_mod343_17_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 1372 = 1046) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  obtain ⟨t, rfl⟩ : ∃ t, n = 1372 * t + 1046 := ⟨(n - 1046) / 1372, by omega⟩
  exact ⟨1372 * t + 1039, aff7_mod343_17 t⟩

lemma aff7_mod343_21 (t : ℕ) :
    1 ≤ (392 * t + 691) ∧ (392 * t + 691) ≤ (1372 * t + 2422) ∧ Nat.gcd (1372 * t + 2422) (392 * t + 691) = 1 ∧
    cfLen ((1372 * t + 2422) ^ 2) ((392 * t + 691) ^ 2) = 2 * cfLen (1372 * t + 2422) (392 * t + 691) := by
  have s0 := terminal (6) (by decide)
  have s1 := prepend_eq (1) (Nat.succ_pos 0) s0 (c := 7) (rfl)
  have s2 := prepend_eq (28 * t + 48) (Nat.add_pos_right _ (Nat.succ_pos 47)) s1 (c := 196 * t + 342) (by ring)
  have s3 := prepend_eq (1) (Nat.succ_pos 0) s2 (c := 196 * t + 349) (by ring)
  have s4 := prepend_eq (1) (Nat.succ_pos 0) s3 (c := 392 * t + 691) (by ring)
  have s5 := prepend_eq (3) (Nat.succ_pos 2) s4 (c := 1372 * t + 2422) (by ring)
  have q0 := terminal (2) (by decide)
  have q1 := prepend_eq (7) (Nat.succ_pos 6) q0 (c := 15) (rfl)
  have q2 := prepend_eq (1) (Nat.succ_pos 0) q1 (c := 17) (rfl)
  have q3 := prepend_eq (1) (Nat.succ_pos 0) q2 (c := 32) (rfl)
  have q4 := prepend_eq (1) (Nat.succ_pos 0) q3 (c := 49) (rfl)
  have q5 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q4 (c := 49 * t + 81) (by ring)
  have q6 := prepend_eq (9) (Nat.succ_pos 8) q5 (c := 441 * t + 778) (by ring)
  have q7 := prepend_eq (87) (Nat.succ_pos 86) q6 (c := 38416 * t + 67767) (by ring)
  have q8 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q7 (c := 38416 * t ^ 2 + 106624 * t + 68545) (by ring)
  have q9 := prepend_eq (1) (Nat.succ_pos 0) q8 (c := 38416 * t ^ 2 + 145040 * t + 136312) (by ring)
  have q10 := prepend_eq (3) (Nat.succ_pos 2) q9 (c := (392 * t + 691) ^ 2) (by ring)
  have q11 := prepend_eq (12) (Nat.succ_pos 11) q10 (c := (1372 * t + 2422) ^ 2) (by ring)
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

lemma aff7_mod343_21_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 1372 = 1050) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h1050 : n = 1050
  · subst h1050; exact ⟨47, by decide, by decide, by decide, by have hs : cfLen 1050 47 = 4 := S 46 16 rfl (S 15 15 rfl (S 14 1 rfl (S 0 0 rfl (Z 1)))); have hq : cfLen 1102500 2209 = 8 := S 2208 209 rfl (S 208 119 rfl (S 118 90 rfl (S 89 29 rfl (S 28 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))); change cfLen 1102500 2209 = 2 * cfLen 1050 47; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 1372 * t + 2422 := ⟨(n - 2422) / 1372, by omega⟩
  exact ⟨392 * t + 691, aff7_mod343_21 t⟩

lemma aff7_mod343_24 (t : ℕ) :
    1 ≤ (1372 * t + 2075) ∧ (1372 * t + 2075) ≤ (1372 * t + 2082) ∧ Nat.gcd (1372 * t + 2082) (1372 * t + 2075) = 1 ∧
    cfLen ((1372 * t + 2082) ^ 2) ((1372 * t + 2075) ^ 2) = 2 * cfLen (1372 * t + 2082) (1372 * t + 2075) := by
  have s0 := terminal (3) (by decide)
  have s1 := prepend_eq (2) (Nat.succ_pos 1) s0 (c := 7) (rfl)
  have s2 := prepend_eq (196 * t + 296) (Nat.add_pos_right _ (Nat.succ_pos 295)) s1 (c := 1372 * t + 2075) (by ring)
  have s3 := prepend_eq (1) (Nat.succ_pos 0) s2 (c := 1372 * t + 2082) (by ring)
  have q0 := terminal (2) (by decide)
  have q1 := prepend_eq (170) (Nat.succ_pos 169) q0 (c := 341) (rfl)
  have q2 := prepend_eq (1) (Nat.succ_pos 0) q1 (c := 343) (rfl)
  have q3 := prepend_eq (2 * t + 2) (Nat.add_pos_right _ (Nat.succ_pos 1)) q2 (c := 686 * t + 1027) (by ring)
  have q4 := prepend_eq (27) (Nat.succ_pos 26) q3 (c := 18522 * t + 28072) (by ring)
  have q5 := prepend_eq (1) (Nat.succ_pos 0) q4 (c := 19208 * t + 29099) (by ring)
  have q6 := prepend_eq (98 * t + 147) (Nat.add_pos_right _ (Nat.succ_pos 146)) q5 (c := (1372 * t + 2075) ^ 2) (by ring)
  have q7 := prepend_eq (1) (Nat.succ_pos 0) q6 (c := (1372 * t + 2082) ^ 2) (by ring)
  exact ⟨by omega, by omega, s3.2.2.1, by rw [s3.2.2.2, q7.2.2.2]⟩

lemma aff7_mod343_24_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 1372 = 710) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h710 : n = 710
  · subst h710; exact ⟨39, by decide, by decide, by decide, by have hs : cfLen 710 39 = 4 := S 38 8 rfl (S 7 7 rfl (S 6 1 rfl (S 0 0 rfl (Z 1)))); have hq : cfLen 504100 1521 = 8 := S 1520 649 rfl (S 648 223 rfl (S 222 203 rfl (S 202 20 rfl (S 19 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))); change cfLen 504100 1521 = 2 * cfLen 710 39; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 1372 * t + 2082 := ⟨(n - 2082) / 1372, by omega⟩
  exact ⟨1372 * t + 2075, aff7_mod343_24 t⟩

lemma aff7_mod343_28 (t : ℕ) :
    1 ≤ (196 * t + 297) ∧ (196 * t + 297) ≤ (1372 * t + 2086) ∧ Nat.gcd (1372 * t + 2086) (196 * t + 297) = 1 ∧
    cfLen ((1372 * t + 2086) ^ 2) ((196 * t + 297) ^ 2) = 2 * cfLen (1372 * t + 2086) (196 * t + 297) := by
  have s0 := terminal (3) (by decide)
  have s1 := prepend_eq (2) (Nat.succ_pos 1) s0 (c := 7) (rfl)
  have s2 := prepend_eq (28 * t + 42) (Nat.add_pos_right _ (Nat.succ_pos 41)) s1 (c := 196 * t + 297) (by ring)
  have s3 := prepend_eq (7) (Nat.succ_pos 6) s2 (c := 1372 * t + 2086) (by ring)
  have q0 := terminal (8) (by decide)
  have q1 := prepend_eq (5) (Nat.succ_pos 4) q0 (c := 41) (rfl)
  have q2 := prepend_eq (1) (Nat.succ_pos 0) q1 (c := 49) (rfl)
  have q3 := prepend_eq (2 * t + 2) (Nat.add_pos_right _ (Nat.succ_pos 1)) q2 (c := 98 * t + 139) (by ring)
  have q4 := prepend_eq (5) (Nat.succ_pos 4) q3 (c := 490 * t + 744) (by ring)
  have q5 := prepend_eq (39) (Nat.succ_pos 38) q4 (c := 19208 * t + 29155) (by ring)
  have q6 := prepend_eq (2 * t + 3) (Nat.add_pos_right _ (Nat.succ_pos 2)) q5 (c := (196 * t + 297) ^ 2) (by ring)
  have q7 := prepend_eq (49) (Nat.succ_pos 48) q6 (c := (1372 * t + 2086) ^ 2) (by ring)
  exact ⟨by omega, by omega, s3.2.2.1, by rw [s3.2.2.2, q7.2.2.2]⟩

lemma aff7_mod343_28_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 1372 = 714) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h714 : n = 714
  · subst h714; exact ⟨13, by decide, by decide, by decide, by have hs : cfLen 714 13 = 3 := S 12 12 rfl (S 11 1 rfl (S 0 0 rfl (Z 1))); have hq : cfLen 509796 169 = 6 := S 168 92 rfl (S 91 77 rfl (S 76 15 rfl (S 14 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))); change cfLen 509796 169 = 2 * cfLen 714 13; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 1372 * t + 2086 := ⟨(n - 2086) / 1372, by omega⟩
  exact ⟨196 * t + 297, aff7_mod343_28 t⟩

lemma aff7_mod343_33 (t : ℕ) :
    1 ≤ (1372 * t + 1055) ∧ (1372 * t + 1055) ≤ (1372 * t + 1062) ∧ Nat.gcd (1372 * t + 1062) (1372 * t + 1055) = 1 ∧
    cfLen ((1372 * t + 1062) ^ 2) ((1372 * t + 1055) ^ 2) = 2 * cfLen (1372 * t + 1062) (1372 * t + 1055) := by
  have s0 := terminal (2) (by decide)
  have s1 := prepend_eq (2) (Nat.succ_pos 1) s0 (c := 5) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 7) (rfl)
  have s3 := prepend_eq (196 * t + 150) (Nat.add_pos_right _ (Nat.succ_pos 149)) s2 (c := 1372 * t + 1055) (by ring)
  have s4 := prepend_eq (1) (Nat.succ_pos 0) s3 (c := 1372 * t + 1062) (by ring)
  have q0 := terminal (2) (by decide)
  have q1 := prepend_eq (18) (Nat.succ_pos 17) q0 (c := 37) (rfl)
  have q2 := prepend_eq (1) (Nat.succ_pos 0) q1 (c := 39) (rfl)
  have q3 := prepend_eq (1) (Nat.succ_pos 0) q2 (c := 76) (rfl)
  have q4 := prepend_eq (4) (Nat.succ_pos 3) q3 (c := 343) (rfl)
  have q5 := prepend_eq (2 * t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q4 (c := 686 * t + 419) (by ring)
  have q6 := prepend_eq (3) (Nat.succ_pos 2) q5 (c := 2058 * t + 1600) (by ring)
  have q7 := prepend_eq (9) (Nat.succ_pos 8) q6 (c := 19208 * t + 14819) (by ring)
  have q8 := prepend_eq (98 * t + 75) (Nat.add_pos_right _ (Nat.succ_pos 74)) q7 (c := (1372 * t + 1055) ^ 2) (by ring)
  have q9 := prepend_eq (1) (Nat.succ_pos 0) q8 (c := (1372 * t + 1062) ^ 2) (by ring)
  exact ⟨by omega, by omega, s4.2.2.1, by rw [s4.2.2.2, q9.2.2.2]⟩

lemma aff7_mod343_33_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 1372 = 1062) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  obtain ⟨t, rfl⟩ : ∃ t, n = 1372 * t + 1062 := ⟨(n - 1062) / 1372, by omega⟩
  exact ⟨1372 * t + 1055, aff7_mod343_33 t⟩

lemma aff7_mod343_47 (t : ℕ) :
    1 ≤ (1372 * t + 1755) ∧ (1372 * t + 1755) ≤ (1372 * t + 1762) ∧ Nat.gcd (1372 * t + 1762) (1372 * t + 1755) = 1 ∧
    cfLen ((1372 * t + 1762) ^ 2) ((1372 * t + 1755) ^ 2) = 2 * cfLen (1372 * t + 1762) (1372 * t + 1755) := by
  have s0 := terminal (2) (by decide)
  have s1 := prepend_eq (2) (Nat.succ_pos 1) s0 (c := 5) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 7) (rfl)
  have s3 := prepend_eq (196 * t + 250) (Nat.add_pos_right _ (Nat.succ_pos 249)) s2 (c := 1372 * t + 1755) (by ring)
  have s4 := prepend_eq (1) (Nat.succ_pos 0) s3 (c := 1372 * t + 1762) (by ring)
  have q0 := terminal (5) (by decide)
  have q1 := prepend_eq (1) (Nat.succ_pos 0) q0 (c := 6) (rfl)
  have q2 := prepend_eq (1) (Nat.succ_pos 0) q1 (c := 11) (rfl)
  have q3 := prepend_eq (7) (Nat.succ_pos 6) q2 (c := 83) (rfl)
  have q4 := prepend_eq (4) (Nat.succ_pos 3) q3 (c := 343) (rfl)
  have q5 := prepend_eq (2 * t + 2) (Nat.add_pos_right _ (Nat.succ_pos 1)) q4 (c := 686 * t + 769) (by ring)
  have q6 := prepend_eq (3) (Nat.succ_pos 2) q5 (c := 2058 * t + 2650) (by ring)
  have q7 := prepend_eq (9) (Nat.succ_pos 8) q6 (c := 19208 * t + 24619) (by ring)
  have q8 := prepend_eq (98 * t + 125) (Nat.add_pos_right _ (Nat.succ_pos 124)) q7 (c := (1372 * t + 1755) ^ 2) (by ring)
  have q9 := prepend_eq (1) (Nat.succ_pos 0) q8 (c := (1372 * t + 1762) ^ 2) (by ring)
  exact ⟨by omega, by omega, s4.2.2.1, by rw [s4.2.2.2, q9.2.2.2]⟩

lemma aff7_mod343_47_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 1372 = 390) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h390 : n = 390
  · subst h390; exact ⟨23, by decide, by decide, by decide, by have hs : cfLen 390 23 = 3 := S 22 22 rfl (S 21 1 rfl (S 0 0 rfl (Z 1))); have hq : cfLen 152100 529 = 6 := S 528 277 rfl (S 276 252 rfl (S 251 25 rfl (S 24 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))); change cfLen 152100 529 = 2 * cfLen 390 23; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 1372 * t + 1762 := ⟨(n - 1762) / 1372, by omega⟩
  exact ⟨1372 * t + 1755, aff7_mod343_47 t⟩

lemma aff7_mod343_56 (t : ℕ) :
    1 ≤ (196 * t + 303) ∧ (196 * t + 303) ≤ (1372 * t + 2114) ∧ Nat.gcd (1372 * t + 2114) (196 * t + 303) = 1 ∧
    cfLen ((1372 * t + 2114) ^ 2) ((196 * t + 303) ^ 2) = 2 * cfLen (1372 * t + 2114) (196 * t + 303) := by
  have s0 := terminal (2) (by decide)
  have s1 := prepend_eq (3) (Nat.succ_pos 2) s0 (c := 7) (rfl)
  have s2 := prepend_eq (28 * t + 42) (Nat.add_pos_right _ (Nat.succ_pos 41)) s1 (c := 196 * t + 296) (by ring)
  have s3 := prepend_eq (1) (Nat.succ_pos 0) s2 (c := 196 * t + 303) (by ring)
  have s4 := prepend_eq (6) (Nat.succ_pos 5) s3 (c := 1372 * t + 2114) (by ring)
  have q0 := terminal (12) (by decide)
  have q1 := prepend_eq (4) (Nat.succ_pos 3) q0 (c := 49) (rfl)
  have q2 := prepend_eq (2 * t + 2) (Nat.add_pos_right _ (Nat.succ_pos 1)) q1 (c := 98 * t + 110) (by ring)
  have q3 := prepend_eq (1) (Nat.succ_pos 0) q2 (c := 98 * t + 159) (by ring)
  have q4 := prepend_eq (5) (Nat.succ_pos 4) q3 (c := 588 * t + 905) (by ring)
  have q5 := prepend_eq (3) (Nat.succ_pos 2) q4 (c := 1862 * t + 2874) (by ring)
  have q6 := prepend_eq (10) (Nat.succ_pos 9) q5 (c := 19208 * t + 29645) (by ring)
  have q7 := prepend_eq (2 * t + 2) (Nat.add_pos_right _ (Nat.succ_pos 1)) q6 (c := 38416 * t ^ 2 + 99568 * t + 62164) (by ring)
  have q8 := prepend_eq (1) (Nat.succ_pos 0) q7 (c := (196 * t + 303) ^ 2) (by ring)
  have q9 := prepend_eq (48) (Nat.succ_pos 47) q8 (c := (1372 * t + 2114) ^ 2) (by ring)
  exact ⟨by omega, by omega, s4.2.2.1, by rw [s4.2.2.2, q9.2.2.2]⟩

lemma aff7_mod343_56_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 1372 = 742) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h742 : n = 742
  · subst h742; exact ⟨3, by decide, by decide, by decide, by have hs : cfLen 742 3 = 2 := S 2 1 rfl (S 0 0 rfl (Z 1)); have hq : cfLen 550564 9 = 4 := S 8 7 rfl (S 6 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))); change cfLen 550564 9 = 2 * cfLen 742 3; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 1372 * t + 2114 := ⟨(n - 2114) / 1372, by omega⟩
  exact ⟨196 * t + 303, aff7_mod343_56 t⟩

lemma aff7_mod343_63 (t : ℕ) :
    1 ≤ (392 * t + 509) ∧ (392 * t + 509) ≤ (1372 * t + 1778) ∧ Nat.gcd (1372 * t + 1778) (392 * t + 509) = 1 ∧
    cfLen ((1372 * t + 1778) ^ 2) ((392 * t + 509) ^ 2) = 2 * cfLen (1372 * t + 1778) (392 * t + 509) := by
  have s0 := terminal (6) (by decide)
  have s1 := prepend_eq (1) (Nat.succ_pos 0) s0 (c := 7) (rfl)
  have s2 := prepend_eq (28 * t + 35) (Nat.add_pos_right _ (Nat.succ_pos 34)) s1 (c := 196 * t + 251) (by ring)
  have s3 := prepend_eq (2) (Nat.succ_pos 1) s2 (c := 392 * t + 509) (by ring)
  have s4 := prepend_eq (3) (Nat.succ_pos 2) s3 (c := 1372 * t + 1778) (by ring)
  have q0 := terminal (2) (by decide)
  have q1 := prepend_eq (24) (Nat.succ_pos 23) q0 (c := 49) (rfl)
  have q2 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q1 (c := 49 * t + 51) (by ring)
  have q3 := prepend_eq (3) (Nat.succ_pos 2) q2 (c := 147 * t + 202) (by ring)
  have q4 := prepend_eq (1) (Nat.succ_pos 0) q3 (c := 196 * t + 253) (by ring)
  have q5 := prepend_eq (9) (Nat.succ_pos 8) q4 (c := 1911 * t + 2479) (by ring)
  have q6 := prepend_eq (20) (Nat.succ_pos 19) q5 (c := 38416 * t + 49833) (by ring)
  have q7 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q6 (c := 38416 * t ^ 2 + 90160 * t + 52312) (by ring)
  have q8 := prepend_eq (4) (Nat.succ_pos 3) q7 (c := (392 * t + 509) ^ 2) (by ring)
  have q9 := prepend_eq (12) (Nat.succ_pos 11) q8 (c := (1372 * t + 1778) ^ 2) (by ring)
  exact ⟨by omega, by omega, s4.2.2.1, by rw [s4.2.2.2, q9.2.2.2]⟩

lemma aff7_mod343_63_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 1372 = 406) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h406 : n = 406
  · subst h406; exact ⟨17, by decide, by decide, by decide, by have hs : cfLen 406 17 = 4 := S 16 15 rfl (S 14 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))); have hq : cfLen 164836 289 = 8 := S 288 106 rfl (S 105 77 rfl (S 76 29 rfl (S 28 19 rfl (S 18 10 rfl (S 9 9 rfl (S 8 1 rfl (S 0 0 rfl (Z 1)))))))); change cfLen 164836 289 = 2 * cfLen 406 17; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 1372 * t + 1778 := ⟨(n - 1778) / 1372, by omega⟩
  exact ⟨392 * t + 509, aff7_mod343_63 t⟩

lemma aff7_mod343_80 (t : ℕ) :
    1 ≤ (1372 * t + 759) ∧ (1372 * t + 759) ≤ (1372 * t + 766) ∧ Nat.gcd (1372 * t + 766) (1372 * t + 759) = 1 ∧
    cfLen ((1372 * t + 766) ^ 2) ((1372 * t + 759) ^ 2) = 2 * cfLen (1372 * t + 766) (1372 * t + 759) := by
  have s0 := terminal (3) (by decide)
  have s1 := prepend_eq (2) (Nat.succ_pos 1) s0 (c := 7) (rfl)
  have s2 := prepend_eq (196 * t + 108) (Nat.add_pos_right _ (Nat.succ_pos 107)) s1 (c := 1372 * t + 759) (by ring)
  have s3 := prepend_eq (1) (Nat.succ_pos 0) s2 (c := 1372 * t + 766) (by ring)
  have q0 := terminal (5) (by decide)
  have q1 := prepend_eq (5) (Nat.succ_pos 4) q0 (c := 26) (rfl)
  have q2 := prepend_eq (13) (Nat.succ_pos 12) q1 (c := 343) (rfl)
  have q3 := prepend_eq (2 * t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q2 (c := 686 * t + 369) (by ring)
  have q4 := prepend_eq (27) (Nat.succ_pos 26) q3 (c := 18522 * t + 10306) (by ring)
  have q5 := prepend_eq (1) (Nat.succ_pos 0) q4 (c := 19208 * t + 10675) (by ring)
  have q6 := prepend_eq (98 * t + 53) (Nat.add_pos_right _ (Nat.succ_pos 52)) q5 (c := (1372 * t + 759) ^ 2) (by ring)
  have q7 := prepend_eq (1) (Nat.succ_pos 0) q6 (c := (1372 * t + 766) ^ 2) (by ring)
  exact ⟨by omega, by omega, s3.2.2.1, by rw [s3.2.2.2, q7.2.2.2]⟩

lemma aff7_mod343_80_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 1372 = 766) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  obtain ⟨t, rfl⟩ : ∃ t, n = 1372 * t + 766 := ⟨(n - 766) / 1372, by omega⟩
  exact ⟨1372 * t + 759, aff7_mod343_80 t⟩

lemma aff7_mod343_84 (t : ℕ) :
    1 ≤ (196 * t + 307) ∧ (196 * t + 307) ≤ (1372 * t + 2142) ∧ Nat.gcd (1372 * t + 2142) (196 * t + 307) = 1 ∧
    cfLen ((1372 * t + 2142) ^ 2) ((196 * t + 307) ^ 2) = 2 * cfLen (1372 * t + 2142) (196 * t + 307) := by
  have s0 := terminal (6) (by decide)
  have s1 := prepend_eq (1) (Nat.succ_pos 0) s0 (c := 7) (rfl)
  have s2 := prepend_eq (28 * t + 42) (Nat.add_pos_right _ (Nat.succ_pos 41)) s1 (c := 196 * t + 300) (by ring)
  have s3 := prepend_eq (1) (Nat.succ_pos 0) s2 (c := 196 * t + 307) (by ring)
  have s4 := prepend_eq (6) (Nat.succ_pos 5) s3 (c := 1372 * t + 2142) (by ring)
  have q0 := terminal (48) (by decide)
  have q1 := prepend_eq (1) (Nat.succ_pos 0) q0 (c := 49) (rfl)
  have q2 := prepend_eq (2 * t + 2) (Nat.add_pos_right _ (Nat.succ_pos 1)) q1 (c := 98 * t + 146) (by ring)
  have q3 := prepend_eq (6) (Nat.succ_pos 5) q2 (c := 588 * t + 925) (by ring)
  have q4 := prepend_eq (1) (Nat.succ_pos 0) q3 (c := 686 * t + 1071) (by ring)
  have q5 := prepend_eq (3) (Nat.succ_pos 2) q4 (c := 2646 * t + 4138) (by ring)
  have q6 := prepend_eq (7) (Nat.succ_pos 6) q5 (c := 19208 * t + 30037) (by ring)
  have q7 := prepend_eq (2 * t + 2) (Nat.add_pos_right _ (Nat.succ_pos 1)) q6 (c := 38416 * t ^ 2 + 101136 * t + 64212) (by ring)
  have q8 := prepend_eq (1) (Nat.succ_pos 0) q7 (c := (196 * t + 307) ^ 2) (by ring)
  have q9 := prepend_eq (48) (Nat.succ_pos 47) q8 (c := (1372 * t + 2142) ^ 2) (by ring)
  exact ⟨by omega, by omega, s4.2.2.1, by rw [s4.2.2.2, q9.2.2.2]⟩

lemma aff7_mod343_84_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 1372 = 770) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h770 : n = 770
  · subst h770; exact ⟨13, by decide, by decide, by decide, by have hs : cfLen 770 13 = 3 := S 12 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1))); have hq : cfLen 592900 169 = 6 := S 168 48 rfl (S 47 25 rfl (S 24 23 rfl (S 22 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))); change cfLen 592900 169 = 2 * cfLen 770 13; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 1372 * t + 2142 := ⟨(n - 2142) / 1372, by omega⟩
  exact ⟨196 * t + 307, aff7_mod343_84 t⟩

lemma aff7_mod343_91 (t : ℕ) :
    1 ≤ (392 * t + 517) ∧ (392 * t + 517) ≤ (1372 * t + 1806) ∧ Nat.gcd (1372 * t + 1806) (392 * t + 517) = 1 ∧
    cfLen ((1372 * t + 1806) ^ 2) ((392 * t + 517) ^ 2) = 2 * cfLen (1372 * t + 1806) (392 * t + 517) := by
  have s0 := terminal (3) (by decide)
  have s1 := prepend_eq (2) (Nat.succ_pos 1) s0 (c := 7) (rfl)
  have s2 := prepend_eq (28 * t + 36) (Nat.add_pos_right _ (Nat.succ_pos 35)) s1 (c := 196 * t + 255) (by ring)
  have s3 := prepend_eq (2) (Nat.succ_pos 1) s2 (c := 392 * t + 517) (by ring)
  have s4 := prepend_eq (3) (Nat.succ_pos 2) s3 (c := 1372 * t + 1806) (by ring)
  have q0 := terminal (12) (by decide)
  have q1 := prepend_eq (4) (Nat.succ_pos 3) q0 (c := 49) (rfl)
  have q2 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q1 (c := 49 * t + 61) (by ring)
  have q3 := prepend_eq (13) (Nat.succ_pos 12) q2 (c := 637 * t + 842) (by ring)
  have q4 := prepend_eq (1) (Nat.succ_pos 0) q3 (c := 686 * t + 903) (by ring)
  have q5 := prepend_eq (3) (Nat.succ_pos 2) q4 (c := 2695 * t + 3551) (by ring)
  have q6 := prepend_eq (14) (Nat.succ_pos 13) q5 (c := 38416 * t + 50617) (by ring)
  have q7 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q6 (c := 38416 * t ^ 2 + 91728 * t + 54168) (by ring)
  have q8 := prepend_eq (4) (Nat.succ_pos 3) q7 (c := (392 * t + 517) ^ 2) (by ring)
  have q9 := prepend_eq (12) (Nat.succ_pos 11) q8 (c := (1372 * t + 1806) ^ 2) (by ring)
  exact ⟨by omega, by omega, s4.2.2.1, by rw [s4.2.2.2, q9.2.2.2]⟩

lemma aff7_mod343_91_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 1372 = 434) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h434 : n = 434
  · subst h434; exact ⟨11, by decide, by decide, by decide, by have hs : cfLen 434 11 = 3 := S 10 5 rfl (S 4 1 rfl (S 0 0 rfl (Z 1))); have hq : cfLen 188356 121 = 6 := S 120 80 rfl (S 79 41 rfl (S 40 39 rfl (S 38 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))); change cfLen 188356 121 = 2 * cfLen 434 11; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 1372 * t + 1806 := ⟨(n - 1806) / 1372, by omega⟩
  exact ⟨392 * t + 517, aff7_mod343_91 t⟩

lemma aff7_mod343_112 (t : ℕ) :
    1 ≤ (196 * t + 311) ∧ (196 * t + 311) ≤ (1372 * t + 2170) ∧ Nat.gcd (1372 * t + 2170) (196 * t + 311) = 1 ∧
    cfLen ((1372 * t + 2170) ^ 2) ((196 * t + 311) ^ 2) = 2 * cfLen (1372 * t + 2170) (196 * t + 311) := by
  have s0 := terminal (3) (by decide)
  have s1 := prepend_eq (2) (Nat.succ_pos 1) s0 (c := 7) (rfl)
  have s2 := prepend_eq (28 * t + 43) (Nat.add_pos_right _ (Nat.succ_pos 42)) s1 (c := 196 * t + 304) (by ring)
  have s3 := prepend_eq (1) (Nat.succ_pos 0) s2 (c := 196 * t + 311) (by ring)
  have s4 := prepend_eq (6) (Nat.succ_pos 5) s3 (c := 1372 * t + 2170) (by ring)
  have q0 := terminal (6) (by decide)
  have q1 := prepend_eq (1) (Nat.succ_pos 0) q0 (c := 7) (rfl)
  have q2 := prepend_eq (98 * t + 154) (Nat.add_pos_right _ (Nat.succ_pos 153)) q1 (c := 686 * t + 1084) (by ring)
  have q3 := prepend_eq (2) (Nat.succ_pos 1) q2 (c := 1372 * t + 2175) (by ring)
  have q4 := prepend_eq (1) (Nat.succ_pos 0) q3 (c := 2058 * t + 3259) (by ring)
  have q5 := prepend_eq (1) (Nat.succ_pos 0) q4 (c := 3430 * t + 5434) (by ring)
  have q6 := prepend_eq (5) (Nat.succ_pos 4) q5 (c := 19208 * t + 30429) (by ring)
  have q7 := prepend_eq (2 * t + 2) (Nat.add_pos_right _ (Nat.succ_pos 1)) q6 (c := 38416 * t ^ 2 + 102704 * t + 66292) (by ring)
  have q8 := prepend_eq (1) (Nat.succ_pos 0) q7 (c := (196 * t + 311) ^ 2) (by ring)
  have q9 := prepend_eq (48) (Nat.succ_pos 47) q8 (c := (1372 * t + 2170) ^ 2) (by ring)
  exact ⟨by omega, by omega, s4.2.2.1, by rw [s4.2.2.2, q9.2.2.2]⟩

lemma aff7_mod343_112_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 1372 = 798) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h798 : n = 798
  · subst h798; exact ⟨65, by decide, by decide, by decide, by have hs : cfLen 798 65 = 7 := S 64 18 rfl (S 17 11 rfl (S 10 7 rfl (S 6 4 rfl (S 3 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1))))))); have hq : cfLen 636804 4225 = 14 := S 4224 3054 rfl (S 3053 1171 rfl (S 1170 712 rfl (S 711 459 rfl (S 458 253 rfl (S 252 206 rfl (S 205 47 rfl (S 46 18 rfl (S 17 11 rfl (S 10 7 rfl (S 6 4 rfl (S 3 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))))))))))))); change cfLen 636804 4225 = 2 * cfLen 798 65; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 1372 * t + 2170 := ⟨(n - 2170) / 1372, by omega⟩
  exact ⟨196 * t + 311, aff7_mod343_112 t⟩

lemma aff7_mod343_124 (t : ℕ) :
    1 ≤ (1372 * t + 2175) ∧ (1372 * t + 2175) ≤ (1372 * t + 2182) ∧ Nat.gcd (1372 * t + 2182) (1372 * t + 2175) = 1 ∧
    cfLen ((1372 * t + 2182) ^ 2) ((1372 * t + 2175) ^ 2) = 2 * cfLen (1372 * t + 2182) (1372 * t + 2175) := by
  have s0 := terminal (2) (by decide)
  have s1 := prepend_eq (2) (Nat.succ_pos 1) s0 (c := 5) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 7) (rfl)
  have s3 := prepend_eq (196 * t + 310) (Nat.add_pos_right _ (Nat.succ_pos 309)) s2 (c := 1372 * t + 2175) (by ring)
  have s4 := prepend_eq (1) (Nat.succ_pos 0) s3 (c := 1372 * t + 2182) (by ring)
  have q0 := terminal (7) (by decide)
  have q1 := prepend_eq (6) (Nat.succ_pos 5) q0 (c := 43) (rfl)
  have q2 := prepend_eq (1) (Nat.succ_pos 0) q1 (c := 50) (rfl)
  have q3 := prepend_eq (5) (Nat.succ_pos 4) q2 (c := 293) (rfl)
  have q4 := prepend_eq (1) (Nat.succ_pos 0) q3 (c := 343) (rfl)
  have q5 := prepend_eq (2 * t + 2) (Nat.add_pos_right _ (Nat.succ_pos 1)) q4 (c := 686 * t + 979) (by ring)
  have q6 := prepend_eq (3) (Nat.succ_pos 2) q5 (c := 2058 * t + 3280) (by ring)
  have q7 := prepend_eq (9) (Nat.succ_pos 8) q6 (c := 19208 * t + 30499) (by ring)
  have q8 := prepend_eq (98 * t + 155) (Nat.add_pos_right _ (Nat.succ_pos 154)) q7 (c := (1372 * t + 2175) ^ 2) (by ring)
  have q9 := prepend_eq (1) (Nat.succ_pos 0) q8 (c := (1372 * t + 2182) ^ 2) (by ring)
  exact ⟨by omega, by omega, s4.2.2.1, by rw [s4.2.2.2, q9.2.2.2]⟩

lemma aff7_mod343_124_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 1372 = 810) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h810 : n = 810
  · subst h810; exact ⟨31, by decide, by decide, by decide, by have hs : cfLen 810 31 = 4 := S 30 4 rfl (S 3 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))); have hq : cfLen 656100 961 = 8 := S 960 698 rfl (S 697 263 rfl (S 262 172 rfl (S 171 91 rfl (S 90 81 rfl (S 80 10 rfl (S 9 1 rfl (S 0 0 rfl (Z 1)))))))); change cfLen 656100 961 = 2 * cfLen 810 31; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 1372 * t + 2182 := ⟨(n - 2182) / 1372, by omega⟩
  exact ⟨1372 * t + 2175, aff7_mod343_124 t⟩

lemma aff7_mod343_128 (t : ℕ) :
    1 ≤ (1372 * t + 807) ∧ (1372 * t + 807) ≤ (1372 * t + 814) ∧ Nat.gcd (1372 * t + 814) (1372 * t + 807) = 1 ∧
    cfLen ((1372 * t + 814) ^ 2) ((1372 * t + 807) ^ 2) = 2 * cfLen (1372 * t + 814) (1372 * t + 807) := by
  have s0 := terminal (2) (by decide)
  have s1 := prepend_eq (3) (Nat.succ_pos 2) s0 (c := 7) (rfl)
  have s2 := prepend_eq (196 * t + 115) (Nat.add_pos_right _ (Nat.succ_pos 114)) s1 (c := 1372 * t + 807) (by ring)
  have s3 := prepend_eq (1) (Nat.succ_pos 0) s2 (c := 1372 * t + 814) (by ring)
  have q0 := terminal (343) (by decide)
  have q1 := prepend_eq (2 * t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q0 (c := 686 * t + 344) (by ring)
  have q2 := prepend_eq (5) (Nat.succ_pos 4) q1 (c := 3430 * t + 2063) (by ring)
  have q3 := prepend_eq (1) (Nat.succ_pos 0) q2 (c := 4116 * t + 2407) (by ring)
  have q4 := prepend_eq (1) (Nat.succ_pos 0) q3 (c := 7546 * t + 4470) (by ring)
  have q5 := prepend_eq (2) (Nat.succ_pos 1) q4 (c := 19208 * t + 11347) (by ring)
  have q6 := prepend_eq (98 * t + 57) (Nat.add_pos_right _ (Nat.succ_pos 56)) q5 (c := (1372 * t + 807) ^ 2) (by ring)
  have q7 := prepend_eq (1) (Nat.succ_pos 0) q6 (c := (1372 * t + 814) ^ 2) (by ring)
  exact ⟨by omega, by omega, s3.2.2.1, by rw [s3.2.2.2, q7.2.2.2]⟩

lemma aff7_mod343_128_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 1372 = 814) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  obtain ⟨t, rfl⟩ : ∃ t, n = 1372 * t + 814 := ⟨(n - 814) / 1372, by omega⟩
  exact ⟨1372 * t + 807, aff7_mod343_128 t⟩

lemma aff7_mod343_140 (t : ℕ) :
    1 ≤ (392 * t + 1019) ∧ (392 * t + 1019) ≤ (1372 * t + 3570) ∧ Nat.gcd (1372 * t + 3570) (392 * t + 1019) = 1 ∧
    cfLen ((1372 * t + 3570) ^ 2) ((392 * t + 1019) ^ 2) = 2 * cfLen (1372 * t + 3570) (392 * t + 1019) := by
  have s0 := terminal (2) (by decide)
  have s1 := prepend_eq (3) (Nat.succ_pos 2) s0 (c := 7) (rfl)
  have s2 := prepend_eq (28 * t + 72) (Nat.add_pos_right _ (Nat.succ_pos 71)) s1 (c := 196 * t + 506) (by ring)
  have s3 := prepend_eq (1) (Nat.succ_pos 0) s2 (c := 196 * t + 513) (by ring)
  have s4 := prepend_eq (1) (Nat.succ_pos 0) s3 (c := 392 * t + 1019) (by ring)
  have s5 := prepend_eq (3) (Nat.succ_pos 2) s4 (c := 1372 * t + 3570) (by ring)
  have q0 := terminal (7) (by decide)
  have q1 := prepend_eq (49 * t + 127) (Nat.add_pos_right _ (Nat.succ_pos 126)) q0 (c := 343 * t + 890) (by ring)
  have q2 := prepend_eq (3) (Nat.succ_pos 2) q1 (c := 1029 * t + 2677) (by ring)
  have q3 := prepend_eq (2) (Nat.succ_pos 1) q2 (c := 2401 * t + 6244) (by ring)
  have q4 := prepend_eq (1) (Nat.succ_pos 0) q3 (c := 3430 * t + 8921) (by ring)
  have q5 := prepend_eq (1) (Nat.succ_pos 0) q4 (c := 5831 * t + 15165) (by ring)
  have q6 := prepend_eq (5) (Nat.succ_pos 4) q5 (c := 32585 * t + 84746) (by ring)
  have q7 := prepend_eq (1) (Nat.succ_pos 0) q6 (c := 38416 * t + 99911) (by ring)
  have q8 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q7 (c := 38416 * t ^ 2 + 170912 * t + 184657) (by ring)
  have q9 := prepend_eq (1) (Nat.succ_pos 0) q8 (c := 38416 * t ^ 2 + 209328 * t + 284568) (by ring)
  have q10 := prepend_eq (3) (Nat.succ_pos 2) q9 (c := (392 * t + 1019) ^ 2) (by ring)
  have q11 := prepend_eq (12) (Nat.succ_pos 11) q10 (c := (1372 * t + 3570) ^ 2) (by ring)
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

lemma aff7_mod343_140_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 1372 = 826) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h826 : n = 826
  · subst h826; exact ⟨27, by decide, by decide, by decide, by have hs : cfLen 826 27 = 5 := S 26 16 rfl (S 15 11 rfl (S 10 5 rfl (S 4 1 rfl (S 0 0 rfl (Z 1))))); have hq : cfLen 682276 729 = 10 := S 728 661 rfl (S 660 68 rfl (S 67 49 rfl (S 48 19 rfl (S 18 11 rfl (S 10 8 rfl (S 7 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))))); change cfLen 682276 729 = 2 * cfLen 826 27; rw [hs, hq]⟩
  by_cases h2198 : n = 2198
  · subst h2198; exact ⟨59, by decide, by decide, by decide, by have hs : cfLen 2198 59 = 4 := S 58 15 rfl (S 14 14 rfl (S 13 1 rfl (S 0 0 rfl (Z 1)))); have hq : cfLen 4831204 3481 = 8 := S 3480 3057 rfl (S 3056 424 rfl (S 423 89 rfl (S 88 68 rfl (S 67 21 rfl (S 20 5 rfl (S 4 1 rfl (S 0 0 rfl (Z 1)))))))); change cfLen 4831204 3481 = 2 * cfLen 2198 59; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 1372 * t + 3570 := ⟨(n - 3570) / 1372, by omega⟩
  exact ⟨392 * t + 1019, aff7_mod343_140 t⟩

lemma aff7_mod343_143 (t : ℕ) :
    1 ≤ (1372 * t + 1851) ∧ (1372 * t + 1851) ≤ (1372 * t + 1858) ∧ Nat.gcd (1372 * t + 1858) (1372 * t + 1851) = 1 ∧
    cfLen ((1372 * t + 1858) ^ 2) ((1372 * t + 1851) ^ 2) = 2 * cfLen (1372 * t + 1858) (1372 * t + 1851) := by
  have s0 := terminal (3) (by decide)
  have s1 := prepend_eq (2) (Nat.succ_pos 1) s0 (c := 7) (rfl)
  have s2 := prepend_eq (196 * t + 264) (Nat.add_pos_right _ (Nat.succ_pos 263)) s1 (c := 1372 * t + 1851) (by ring)
  have s3 := prepend_eq (1) (Nat.succ_pos 0) s2 (c := 1372 * t + 1858) (by ring)
  have q0 := terminal (114) (by decide)
  have q1 := prepend_eq (2) (Nat.succ_pos 1) q0 (c := 229) (rfl)
  have q2 := prepend_eq (1) (Nat.succ_pos 0) q1 (c := 343) (rfl)
  have q3 := prepend_eq (2 * t + 2) (Nat.add_pos_right _ (Nat.succ_pos 1)) q2 (c := 686 * t + 915) (by ring)
  have q4 := prepend_eq (27) (Nat.succ_pos 26) q3 (c := 18522 * t + 25048) (by ring)
  have q5 := prepend_eq (1) (Nat.succ_pos 0) q4 (c := 19208 * t + 25963) (by ring)
  have q6 := prepend_eq (98 * t + 131) (Nat.add_pos_right _ (Nat.succ_pos 130)) q5 (c := (1372 * t + 1851) ^ 2) (by ring)
  have q7 := prepend_eq (1) (Nat.succ_pos 0) q6 (c := (1372 * t + 1858) ^ 2) (by ring)
  exact ⟨by omega, by omega, s3.2.2.1, by rw [s3.2.2.2, q7.2.2.2]⟩

lemma aff7_mod343_143_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 1372 = 486) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h486 : n = 486
  · subst h486; exact ⟨5, by decide, by decide, by decide, by have hs : cfLen 486 5 = 2 := S 4 1 rfl (S 0 0 rfl (Z 1)); have hq : cfLen 236196 25 = 4 := S 24 21 rfl (S 20 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1)))); change cfLen 236196 25 = 2 * cfLen 486 5; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 1372 * t + 1858 := ⟨(n - 1858) / 1372, by omega⟩
  exact ⟨1372 * t + 1851, aff7_mod343_143 t⟩

lemma aff7_mod343_145 (t : ℕ) :
    1 ≤ (1372 * t + 1167) ∧ (1372 * t + 1167) ≤ (1372 * t + 1174) ∧ Nat.gcd (1372 * t + 1174) (1372 * t + 1167) = 1 ∧
    cfLen ((1372 * t + 1174) ^ 2) ((1372 * t + 1167) ^ 2) = 2 * cfLen (1372 * t + 1174) (1372 * t + 1167) := by
  have s0 := terminal (2) (by decide)
  have s1 := prepend_eq (2) (Nat.succ_pos 1) s0 (c := 5) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 7) (rfl)
  have s3 := prepend_eq (196 * t + 166) (Nat.add_pos_right _ (Nat.succ_pos 165)) s2 (c := 1372 * t + 1167) (by ring)
  have s4 := prepend_eq (1) (Nat.succ_pos 0) s3 (c := 1372 * t + 1174) (by ring)
  have q0 := terminal (26) (by decide)
  have q1 := prepend_eq (2) (Nat.succ_pos 1) q0 (c := 53) (rfl)
  have q2 := prepend_eq (1) (Nat.succ_pos 0) q1 (c := 79) (rfl)
  have q3 := prepend_eq (1) (Nat.succ_pos 0) q2 (c := 132) (rfl)
  have q4 := prepend_eq (2) (Nat.succ_pos 1) q3 (c := 343) (rfl)
  have q5 := prepend_eq (2 * t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q4 (c := 686 * t + 475) (by ring)
  have q6 := prepend_eq (3) (Nat.succ_pos 2) q5 (c := 2058 * t + 1768) (by ring)
  have q7 := prepend_eq (9) (Nat.succ_pos 8) q6 (c := 19208 * t + 16387) (by ring)
  have q8 := prepend_eq (98 * t + 83) (Nat.add_pos_right _ (Nat.succ_pos 82)) q7 (c := (1372 * t + 1167) ^ 2) (by ring)
  have q9 := prepend_eq (1) (Nat.succ_pos 0) q8 (c := (1372 * t + 1174) ^ 2) (by ring)
  exact ⟨by omega, by omega, s4.2.2.1, by rw [s4.2.2.2, q9.2.2.2]⟩

lemma aff7_mod343_145_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 1372 = 1174) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  obtain ⟨t, rfl⟩ : ∃ t, n = 1372 * t + 1174 := ⟨(n - 1174) / 1372, by omega⟩
  exact ⟨1372 * t + 1167, aff7_mod343_145 t⟩

lemma aff7_mod343_151 (t : ℕ) :
    1 ≤ (1372 * t + 1859) ∧ (1372 * t + 1859) ≤ (1372 * t + 1866) ∧ Nat.gcd (1372 * t + 1866) (1372 * t + 1859) = 1 ∧
    cfLen ((1372 * t + 1866) ^ 2) ((1372 * t + 1859) ^ 2) = 2 * cfLen (1372 * t + 1866) (1372 * t + 1859) := by
  have s0 := terminal (3) (by decide)
  have s1 := prepend_eq (1) (Nat.succ_pos 0) s0 (c := 4) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 7) (rfl)
  have s3 := prepend_eq (196 * t + 265) (Nat.add_pos_right _ (Nat.succ_pos 264)) s2 (c := 1372 * t + 1859) (by ring)
  have s4 := prepend_eq (1) (Nat.succ_pos 0) s3 (c := 1372 * t + 1866) (by ring)
  have q0 := terminal (85) (by decide)
  have q1 := prepend_eq (1) (Nat.succ_pos 0) q0 (c := 86) (rfl)
  have q2 := prepend_eq (3) (Nat.succ_pos 2) q1 (c := 343) (rfl)
  have q3 := prepend_eq (2 * t + 2) (Nat.add_pos_right _ (Nat.succ_pos 1)) q2 (c := 686 * t + 772) (by ring)
  have q4 := prepend_eq (2) (Nat.succ_pos 1) q3 (c := 1372 * t + 1887) (by ring)
  have q5 := prepend_eq (6) (Nat.succ_pos 5) q4 (c := 8918 * t + 12094) (by ring)
  have q6 := prepend_eq (1) (Nat.succ_pos 0) q5 (c := 10290 * t + 13981) (by ring)
  have q7 := prepend_eq (1) (Nat.succ_pos 0) q6 (c := 19208 * t + 26075) (by ring)
  have q8 := prepend_eq (98 * t + 132) (Nat.add_pos_right _ (Nat.succ_pos 131)) q7 (c := (1372 * t + 1859) ^ 2) (by ring)
  have q9 := prepend_eq (1) (Nat.succ_pos 0) q8 (c := (1372 * t + 1866) ^ 2) (by ring)
  exact ⟨by omega, by omega, s4.2.2.1, by rw [s4.2.2.2, q9.2.2.2]⟩

lemma aff7_mod343_151_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 1372 = 494) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h494 : n = 494
  · subst h494; exact ⟨9, by decide, by decide, by decide, by have hs : cfLen 494 9 = 3 := S 8 8 rfl (S 7 1 rfl (S 0 0 rfl (Z 1))); have hq : cfLen 244036 81 = 6 := S 80 64 rfl (S 63 17 rfl (S 16 13 rfl (S 12 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1)))))); change cfLen 244036 81 = 2 * cfLen 494 9; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 1372 * t + 1866 := ⟨(n - 1866) / 1372, by omega⟩
  exact ⟨1372 * t + 1859, aff7_mod343_151 t⟩

lemma aff7_mod343_159 (t : ℕ) :
    1 ≤ (1372 * t + 1867) ∧ (1372 * t + 1867) ≤ (1372 * t + 1874) ∧ Nat.gcd (1372 * t + 1874) (1372 * t + 1867) = 1 ∧
    cfLen ((1372 * t + 1874) ^ 2) ((1372 * t + 1867) ^ 2) = 2 * cfLen (1372 * t + 1874) (1372 * t + 1867) := by
  have s0 := terminal (2) (by decide)
  have s1 := prepend_eq (2) (Nat.succ_pos 1) s0 (c := 5) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 7) (rfl)
  have s3 := prepend_eq (196 * t + 266) (Nat.add_pos_right _ (Nat.succ_pos 265)) s2 (c := 1372 * t + 1867) (by ring)
  have s4 := prepend_eq (1) (Nat.succ_pos 0) s3 (c := 1372 * t + 1874) (by ring)
  have q0 := terminal (2) (by decide)
  have q1 := prepend_eq (4) (Nat.succ_pos 3) q0 (c := 9) (rfl)
  have q2 := prepend_eq (7) (Nat.succ_pos 6) q1 (c := 65) (rfl)
  have q3 := prepend_eq (2) (Nat.succ_pos 1) q2 (c := 139) (rfl)
  have q4 := prepend_eq (2) (Nat.succ_pos 1) q3 (c := 343) (rfl)
  have q5 := prepend_eq (2 * t + 2) (Nat.add_pos_right _ (Nat.succ_pos 1)) q4 (c := 686 * t + 825) (by ring)
  have q6 := prepend_eq (3) (Nat.succ_pos 2) q5 (c := 2058 * t + 2818) (by ring)
  have q7 := prepend_eq (9) (Nat.succ_pos 8) q6 (c := 19208 * t + 26187) (by ring)
  have q8 := prepend_eq (98 * t + 133) (Nat.add_pos_right _ (Nat.succ_pos 132)) q7 (c := (1372 * t + 1867) ^ 2) (by ring)
  have q9 := prepend_eq (1) (Nat.succ_pos 0) q8 (c := (1372 * t + 1874) ^ 2) (by ring)
  exact ⟨by omega, by omega, s4.2.2.1, by rw [s4.2.2.2, q9.2.2.2]⟩

lemma aff7_mod343_159_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 1372 = 502) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h502 : n = 502
  · subst h502; exact ⟨53, by decide, by decide, by decide, by have hs : cfLen 502 53 = 4 := S 52 25 rfl (S 24 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))); have hq : cfLen 252004 2809 = 8 := S 2808 2003 rfl (S 2002 806 rfl (S 805 391 rfl (S 390 24 rfl (S 23 7 rfl (S 6 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))))))); change cfLen 252004 2809 = 2 * cfLen 502 53; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 1372 * t + 1874 := ⟨(n - 1874) / 1372, by omega⟩
  exact ⟨1372 * t + 1867, aff7_mod343_159 t⟩

lemma aff7_mod343_161 (t : ℕ) :
    1 ≤ (392 * t + 731) ∧ (392 * t + 731) ≤ (1372 * t + 2562) ∧ Nat.gcd (1372 * t + 2562) (392 * t + 731) = 1 ∧
    cfLen ((1372 * t + 2562) ^ 2) ((392 * t + 731) ^ 2) = 2 * cfLen (1372 * t + 2562) (392 * t + 731) := by
  have s0 := terminal (2) (by decide)
  have s1 := prepend_eq (2) (Nat.succ_pos 1) s0 (c := 5) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 7) (rfl)
  have s3 := prepend_eq (28 * t + 51) (Nat.add_pos_right _ (Nat.succ_pos 50)) s2 (c := 196 * t + 362) (by ring)
  have s4 := prepend_eq (1) (Nat.succ_pos 0) s3 (c := 196 * t + 369) (by ring)
  have s5 := prepend_eq (1) (Nat.succ_pos 0) s4 (c := 392 * t + 731) (by ring)
  have s6 := prepend_eq (3) (Nat.succ_pos 2) s5 (c := 1372 * t + 2562) (by ring)
  have q0 := terminal (4) (by decide)
  have q1 := prepend_eq (1) (Nat.succ_pos 0) q0 (c := 5) (rfl)
  have q2 := prepend_eq (9) (Nat.succ_pos 8) q1 (c := 49) (rfl)
  have q3 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q2 (c := 49 * t + 54) (by ring)
  have q4 := prepend_eq (1) (Nat.succ_pos 0) q3 (c := 49 * t + 103) (by ring)
  have q5 := prepend_eq (3) (Nat.succ_pos 2) q4 (c := 196 * t + 363) (by ring)
  have q6 := prepend_eq (4) (Nat.succ_pos 3) q5 (c := 833 * t + 1555) (by ring)
  have q7 := prepend_eq (4) (Nat.succ_pos 3) q6 (c := 3528 * t + 6583) (by ring)
  have q8 := prepend_eq (1) (Nat.succ_pos 0) q7 (c := 4361 * t + 8138) (by ring)
  have q9 := prepend_eq (8) (Nat.succ_pos 7) q8 (c := 38416 * t + 71687) (by ring)
  have q10 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q9 (c := 38416 * t ^ 2 + 114464 * t + 79825) (by ring)
  have q11 := prepend_eq (1) (Nat.succ_pos 0) q10 (c := 38416 * t ^ 2 + 152880 * t + 151512) (by ring)
  have q12 := prepend_eq (3) (Nat.succ_pos 2) q11 (c := (392 * t + 731) ^ 2) (by ring)
  have q13 := prepend_eq (12) (Nat.succ_pos 11) q12 (c := (1372 * t + 2562) ^ 2) (by ring)
  exact ⟨by omega, by omega, s6.2.2.1, by rw [s6.2.2.2, q13.2.2.2]⟩

lemma aff7_mod343_161_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 1372 = 1190) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h1190 : n = 1190
  · subst h1190; exact ⟨9, by decide, by decide, by decide, by have hs : cfLen 1190 9 = 3 := S 8 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1))); have hq : cfLen 1416100 81 = 6 := S 80 58 rfl (S 57 23 rfl (S 22 12 rfl (S 11 11 rfl (S 10 1 rfl (S 0 0 rfl (Z 1)))))); change cfLen 1416100 81 = 2 * cfLen 1190 9; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 1372 * t + 2562 := ⟨(n - 2562) / 1372, by omega⟩
  exact ⟨392 * t + 731, aff7_mod343_161 t⟩

lemma aff7_mod343_187 (t : ℕ) :
    1 ≤ (1372 * t + 1895) ∧ (1372 * t + 1895) ≤ (1372 * t + 1902) ∧ Nat.gcd (1372 * t + 1902) (1372 * t + 1895) = 1 ∧
    cfLen ((1372 * t + 1902) ^ 2) ((1372 * t + 1895) ^ 2) = 2 * cfLen (1372 * t + 1902) (1372 * t + 1895) := by
  have s0 := terminal (2) (by decide)
  have s1 := prepend_eq (2) (Nat.succ_pos 1) s0 (c := 5) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 7) (rfl)
  have s3 := prepend_eq (196 * t + 270) (Nat.add_pos_right _ (Nat.succ_pos 269)) s2 (c := 1372 * t + 1895) (by ring)
  have s4 := prepend_eq (1) (Nat.succ_pos 0) s3 (c := 1372 * t + 1902) (by ring)
  have q0 := terminal (2) (by decide)
  have q1 := prepend_eq (2) (Nat.succ_pos 1) q0 (c := 5) (rfl)
  have q2 := prepend_eq (7) (Nat.succ_pos 6) q1 (c := 37) (rfl)
  have q3 := prepend_eq (4) (Nat.succ_pos 3) q2 (c := 153) (rfl)
  have q4 := prepend_eq (2) (Nat.succ_pos 1) q3 (c := 343) (rfl)
  have q5 := prepend_eq (2 * t + 2) (Nat.add_pos_right _ (Nat.succ_pos 1)) q4 (c := 686 * t + 839) (by ring)
  have q6 := prepend_eq (3) (Nat.succ_pos 2) q5 (c := 2058 * t + 2860) (by ring)
  have q7 := prepend_eq (9) (Nat.succ_pos 8) q6 (c := 19208 * t + 26579) (by ring)
  have q8 := prepend_eq (98 * t + 135) (Nat.add_pos_right _ (Nat.succ_pos 134)) q7 (c := (1372 * t + 1895) ^ 2) (by ring)
  have q9 := prepend_eq (1) (Nat.succ_pos 0) q8 (c := (1372 * t + 1902) ^ 2) (by ring)
  exact ⟨by omega, by omega, s4.2.2.1, by rw [s4.2.2.2, q9.2.2.2]⟩

lemma aff7_mod343_187_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 1372 = 530) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h530 : n = 530
  · subst h530; exact ⟨31, by decide, by decide, by decide, by have hs : cfLen 530 31 = 3 := S 30 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1))); have hq : cfLen 280900 961 = 6 := S 960 288 rfl (S 287 97 rfl (S 96 94 rfl (S 93 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))))); change cfLen 280900 961 = 2 * cfLen 530 31; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 1372 * t + 1902 := ⟨(n - 1902) / 1372, by omega⟩
  exact ⟨1372 * t + 1895, aff7_mod343_187 t⟩

lemma aff7_mod343_189 (t : ℕ) :
    1 ≤ (392 * t + 739) ∧ (392 * t + 739) ≤ (1372 * t + 2590) ∧ Nat.gcd (1372 * t + 2590) (392 * t + 739) = 1 ∧
    cfLen ((1372 * t + 2590) ^ 2) ((392 * t + 739) ^ 2) = 2 * cfLen (1372 * t + 2590) (392 * t + 739) := by
  have s0 := terminal (2) (by decide)
  have s1 := prepend_eq (3) (Nat.succ_pos 2) s0 (c := 7) (rfl)
  have s2 := prepend_eq (28 * t + 52) (Nat.add_pos_right _ (Nat.succ_pos 51)) s1 (c := 196 * t + 366) (by ring)
  have s3 := prepend_eq (1) (Nat.succ_pos 0) s2 (c := 196 * t + 373) (by ring)
  have s4 := prepend_eq (1) (Nat.succ_pos 0) s3 (c := 392 * t + 739) (by ring)
  have s5 := prepend_eq (3) (Nat.succ_pos 2) s4 (c := 1372 * t + 2590) (by ring)
  have q0 := terminal (3) (by decide)
  have q1 := prepend_eq (1) (Nat.succ_pos 0) q0 (c := 4) (rfl)
  have q2 := prepend_eq (1) (Nat.succ_pos 0) q1 (c := 7) (rfl)
  have q3 := prepend_eq (49 * t + 91) (Nat.add_pos_right _ (Nat.succ_pos 90)) q2 (c := 343 * t + 641) (by ring)
  have q4 := prepend_eq (1) (Nat.succ_pos 0) q3 (c := 343 * t + 648) (by ring)
  have q5 := prepend_eq (6) (Nat.succ_pos 5) q4 (c := 2401 * t + 4529) (by ring)
  have q6 := prepend_eq (2) (Nat.succ_pos 1) q5 (c := 5145 * t + 9706) (by ring)
  have q7 := prepend_eq (7) (Nat.succ_pos 6) q6 (c := 38416 * t + 72471) (by ring)
  have q8 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q7 (c := 38416 * t ^ 2 + 116032 * t + 82177) (by ring)
  have q9 := prepend_eq (1) (Nat.succ_pos 0) q8 (c := 38416 * t ^ 2 + 154448 * t + 154648) (by ring)
  have q10 := prepend_eq (3) (Nat.succ_pos 2) q9 (c := (392 * t + 739) ^ 2) (by ring)
  have q11 := prepend_eq (12) (Nat.succ_pos 11) q10 (c := (1372 * t + 2590) ^ 2) (by ring)
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

lemma aff7_mod343_189_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 1372 = 1218) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h1218 : n = 1218
  · subst h1218; exact ⟨71, by decide, by decide, by decide, by have hs : cfLen 1218 71 = 4 := S 70 11 rfl (S 10 5 rfl (S 4 1 rfl (S 0 0 rfl (Z 1)))); have hq : cfLen 1483524 5041 = 8 := S 5040 1470 rfl (S 1469 631 rfl (S 630 208 rfl (S 207 7 rfl (S 6 5 rfl (S 4 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))); change cfLen 1483524 5041 = 2 * cfLen 1218 71; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 1372 * t + 2590 := ⟨(n - 2590) / 1372, by omega⟩
  exact ⟨392 * t + 739, aff7_mod343_189 t⟩

lemma aff7_mod343_194 (t : ℕ) :
    1 ≤ (1372 * t + 1559) ∧ (1372 * t + 1559) ≤ (1372 * t + 1566) ∧ Nat.gcd (1372 * t + 1566) (1372 * t + 1559) = 1 ∧
    cfLen ((1372 * t + 1566) ^ 2) ((1372 * t + 1559) ^ 2) = 2 * cfLen (1372 * t + 1566) (1372 * t + 1559) := by
  have s0 := terminal (2) (by decide)
  have s1 := prepend_eq (2) (Nat.succ_pos 1) s0 (c := 5) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 7) (rfl)
  have s3 := prepend_eq (196 * t + 222) (Nat.add_pos_right _ (Nat.succ_pos 221)) s2 (c := 1372 * t + 1559) (by ring)
  have s4 := prepend_eq (1) (Nat.succ_pos 0) s3 (c := 1372 * t + 1566) (by ring)
  have q0 := terminal (2) (by decide)
  have q1 := prepend_eq (6) (Nat.succ_pos 5) q0 (c := 13) (rfl)
  have q2 := prepend_eq (1) (Nat.succ_pos 0) q1 (c := 15) (rfl)
  have q3 := prepend_eq (21) (Nat.succ_pos 20) q2 (c := 328) (rfl)
  have q4 := prepend_eq (1) (Nat.succ_pos 0) q3 (c := 343) (rfl)
  have q5 := prepend_eq (2 * t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q4 (c := 686 * t + 671) (by ring)
  have q6 := prepend_eq (3) (Nat.succ_pos 2) q5 (c := 2058 * t + 2356) (by ring)
  have q7 := prepend_eq (9) (Nat.succ_pos 8) q6 (c := 19208 * t + 21875) (by ring)
  have q8 := prepend_eq (98 * t + 111) (Nat.add_pos_right _ (Nat.succ_pos 110)) q7 (c := (1372 * t + 1559) ^ 2) (by ring)
  have q9 := prepend_eq (1) (Nat.succ_pos 0) q8 (c := (1372 * t + 1566) ^ 2) (by ring)
  exact ⟨by omega, by omega, s4.2.2.1, by rw [s4.2.2.2, q9.2.2.2]⟩

lemma aff7_mod343_194_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 1372 = 194) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h194 : n = 194
  · subst h194; exact ⟨13, by decide, by decide, by decide, by have hs : cfLen 194 13 = 3 := S 12 12 rfl (S 11 1 rfl (S 0 0 rfl (Z 1))); have hq : cfLen 37636 169 = 6 := S 168 118 rfl (S 117 51 rfl (S 50 16 rfl (S 15 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))))); change cfLen 37636 169 = 2 * cfLen 194 13; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 1372 * t + 1566 := ⟨(n - 1566) / 1372, by omega⟩
  exact ⟨1372 * t + 1559, aff7_mod343_194 t⟩

lemma aff7_mod343_196 (t : ℕ) :
    1 ≤ (392 * t + 645) ∧ (392 * t + 645) ≤ (1372 * t + 2254) ∧ Nat.gcd (1372 * t + 2254) (392 * t + 645) = 1 ∧
    cfLen ((1372 * t + 2254) ^ 2) ((392 * t + 645) ^ 2) = 2 * cfLen (1372 * t + 2254) (392 * t + 645) := by
  have s0 := terminal (3) (by decide)
  have s1 := prepend_eq (1) (Nat.succ_pos 0) s0 (c := 4) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 7) (rfl)
  have s3 := prepend_eq (28 * t + 45) (Nat.add_pos_right _ (Nat.succ_pos 44)) s2 (c := 196 * t + 319) (by ring)
  have s4 := prepend_eq (2) (Nat.succ_pos 1) s3 (c := 392 * t + 645) (by ring)
  have s5 := prepend_eq (3) (Nat.succ_pos 2) s4 (c := 1372 * t + 2254) (by ring)
  have q0 := terminal (24) (by decide)
  have q1 := prepend_eq (2) (Nat.succ_pos 1) q0 (c := 49) (rfl)
  have q2 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q1 (c := 49 * t + 73) (by ring)
  have q3 := prepend_eq (6) (Nat.succ_pos 5) q2 (c := 294 * t + 487) (by ring)
  have q4 := prepend_eq (2) (Nat.succ_pos 1) q3 (c := 637 * t + 1047) (by ring)
  have q5 := prepend_eq (11) (Nat.succ_pos 10) q4 (c := 7301 * t + 12004) (by ring)
  have q6 := prepend_eq (1) (Nat.succ_pos 0) q5 (c := 7938 * t + 13051) (by ring)
  have q7 := prepend_eq (1) (Nat.succ_pos 0) q6 (c := 15239 * t + 25055) (by ring)
  have q8 := prepend_eq (2) (Nat.succ_pos 1) q7 (c := 38416 * t + 63161) (by ring)
  have q9 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q8 (c := 38416 * t ^ 2 + 116816 * t + 88216) (by ring)
  have q10 := prepend_eq (4) (Nat.succ_pos 3) q9 (c := (392 * t + 645) ^ 2) (by ring)
  have q11 := prepend_eq (12) (Nat.succ_pos 11) q10 (c := (1372 * t + 2254) ^ 2) (by ring)
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

lemma aff7_mod343_196_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 1372 = 882) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h882 : n = 882
  · subst h882; exact ⟨73, by decide, by decide, by decide, by have hs : cfLen 882 73 = 3 := S 72 6 rfl (S 5 1 rfl (S 0 0 rfl (Z 1))); have hq : cfLen 777924 5329 = 6 := S 5328 5219 rfl (S 5218 110 rfl (S 109 49 rfl (S 48 12 rfl (S 11 1 rfl (S 0 0 rfl (Z 1)))))); change cfLen 777924 5329 = 2 * cfLen 882 73; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 1372 * t + 2254 := ⟨(n - 2254) / 1372, by omega⟩
  exact ⟨392 * t + 645, aff7_mod343_196 t⟩

lemma aff7_mod343_203 (t : ℕ) :
    1 ≤ (392 * t + 549) ∧ (392 * t + 549) ≤ (1372 * t + 1918) ∧ Nat.gcd (1372 * t + 1918) (392 * t + 549) = 1 ∧
    cfLen ((1372 * t + 1918) ^ 2) ((392 * t + 549) ^ 2) = 2 * cfLen (1372 * t + 1918) (392 * t + 549) := by
  have s0 := terminal (2) (by decide)
  have s1 := prepend_eq (2) (Nat.succ_pos 1) s0 (c := 5) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 7) (rfl)
  have s3 := prepend_eq (28 * t + 38) (Nat.add_pos_right _ (Nat.succ_pos 37)) s2 (c := 196 * t + 271) (by ring)
  have s4 := prepend_eq (2) (Nat.succ_pos 1) s3 (c := 392 * t + 549) (by ring)
  have s5 := prepend_eq (3) (Nat.succ_pos 2) s4 (c := 1372 * t + 1918) (by ring)
  have q0 := terminal (6) (by decide)
  have q1 := prepend_eq (1) (Nat.succ_pos 0) q0 (c := 7) (rfl)
  have q2 := prepend_eq (49 * t + 67) (Nat.add_pos_right _ (Nat.succ_pos 66)) q1 (c := 343 * t + 475) (by ring)
  have q3 := prepend_eq (1) (Nat.succ_pos 0) q2 (c := 343 * t + 482) (by ring)
  have q4 := prepend_eq (2) (Nat.succ_pos 1) q3 (c := 1029 * t + 1439) (by ring)
  have q5 := prepend_eq (2) (Nat.succ_pos 1) q4 (c := 2401 * t + 3360) (by ring)
  have q6 := prepend_eq (1) (Nat.succ_pos 0) q5 (c := 3430 * t + 4799) (by ring)
  have q7 := prepend_eq (1) (Nat.succ_pos 0) q6 (c := 5831 * t + 8159) (by ring)
  have q8 := prepend_eq (6) (Nat.succ_pos 5) q7 (c := 38416 * t + 53753) (by ring)
  have q9 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q8 (c := 38416 * t ^ 2 + 98000 * t + 61912) (by ring)
  have q10 := prepend_eq (4) (Nat.succ_pos 3) q9 (c := (392 * t + 549) ^ 2) (by ring)
  have q11 := prepend_eq (12) (Nat.succ_pos 11) q10 (c := (1372 * t + 1918) ^ 2) (by ring)
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

lemma aff7_mod343_203_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 1372 = 546) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h546 : n = 546
  · subst h546; exact ⟨53, by decide, by decide, by decide, by have hs : cfLen 546 53 = 4 := S 52 16 rfl (S 15 5 rfl (S 4 1 rfl (S 0 0 rfl (Z 1)))); have hq : cfLen 298116 2809 = 8 := S 2808 362 rfl (S 361 275 rfl (S 274 87 rfl (S 86 14 rfl (S 13 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))); change cfLen 298116 2809 = 2 * cfLen 546 53; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 1372 * t + 1918 := ⟨(n - 1918) / 1372, by omega⟩
  exact ⟨392 * t + 549, aff7_mod343_203 t⟩

lemma aff7_mod343_215 (t : ℕ) :
    1 ≤ (1372 * t + 1923) ∧ (1372 * t + 1923) ≤ (1372 * t + 1930) ∧ Nat.gcd (1372 * t + 1930) (1372 * t + 1923) = 1 ∧
    cfLen ((1372 * t + 1930) ^ 2) ((1372 * t + 1923) ^ 2) = 2 * cfLen (1372 * t + 1930) (1372 * t + 1923) := by
  have s0 := terminal (2) (by decide)
  have s1 := prepend_eq (2) (Nat.succ_pos 1) s0 (c := 5) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 7) (rfl)
  have s3 := prepend_eq (196 * t + 274) (Nat.add_pos_right _ (Nat.succ_pos 273)) s2 (c := 1372 * t + 1923) (by ring)
  have s4 := prepend_eq (1) (Nat.succ_pos 0) s3 (c := 1372 * t + 1930) (by ring)
  have q0 := terminal (4) (by decide)
  have q1 := prepend_eq (1) (Nat.succ_pos 0) q0 (c := 5) (rfl)
  have q2 := prepend_eq (1) (Nat.succ_pos 0) q1 (c := 9) (rfl)
  have q3 := prepend_eq (18) (Nat.succ_pos 17) q2 (c := 167) (rfl)
  have q4 := prepend_eq (2) (Nat.succ_pos 1) q3 (c := 343) (rfl)
  have q5 := prepend_eq (2 * t + 2) (Nat.add_pos_right _ (Nat.succ_pos 1)) q4 (c := 686 * t + 853) (by ring)
  have q6 := prepend_eq (3) (Nat.succ_pos 2) q5 (c := 2058 * t + 2902) (by ring)
  have q7 := prepend_eq (9) (Nat.succ_pos 8) q6 (c := 19208 * t + 26971) (by ring)
  have q8 := prepend_eq (98 * t + 137) (Nat.add_pos_right _ (Nat.succ_pos 136)) q7 (c := (1372 * t + 1923) ^ 2) (by ring)
  have q9 := prepend_eq (1) (Nat.succ_pos 0) q8 (c := (1372 * t + 1930) ^ 2) (by ring)
  exact ⟨by omega, by omega, s4.2.2.1, by rw [s4.2.2.2, q9.2.2.2]⟩

lemma aff7_mod343_215_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 1372 = 558) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h558 : n = 558
  · subst h558; exact ⟨23, by decide, by decide, by decide, by have hs : cfLen 558 23 = 4 := S 22 6 rfl (S 5 5 rfl (S 4 1 rfl (S 0 0 rfl (Z 1)))); have hq : cfLen 311364 529 = 8 := S 528 312 rfl (S 311 217 rfl (S 216 95 rfl (S 94 27 rfl (S 26 14 rfl (S 13 13 rfl (S 12 1 rfl (S 0 0 rfl (Z 1)))))))); change cfLen 311364 529 = 2 * cfLen 558 23; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 1372 * t + 1930 := ⟨(n - 1930) / 1372, by omega⟩
  exact ⟨1372 * t + 1923, aff7_mod343_215 t⟩

lemma aff7_mod343_229 (t : ℕ) :
    1 ≤ (1372 * t + 1251) ∧ (1372 * t + 1251) ≤ (1372 * t + 1258) ∧ Nat.gcd (1372 * t + 1258) (1372 * t + 1251) = 1 ∧
    cfLen ((1372 * t + 1258) ^ 2) ((1372 * t + 1251) ^ 2) = 2 * cfLen (1372 * t + 1258) (1372 * t + 1251) := by
  have s0 := terminal (2) (by decide)
  have s1 := prepend_eq (2) (Nat.succ_pos 1) s0 (c := 5) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 7) (rfl)
  have s3 := prepend_eq (196 * t + 178) (Nat.add_pos_right _ (Nat.succ_pos 177)) s2 (c := 1372 * t + 1251) (by ring)
  have s4 := prepend_eq (1) (Nat.succ_pos 0) s3 (c := 1372 * t + 1258) (by ring)
  have q0 := terminal (4) (by decide)
  have q1 := prepend_eq (1) (Nat.succ_pos 0) q0 (c := 5) (rfl)
  have q2 := prepend_eq (33) (Nat.succ_pos 32) q1 (c := 169) (rfl)
  have q3 := prepend_eq (1) (Nat.succ_pos 0) q2 (c := 174) (rfl)
  have q4 := prepend_eq (1) (Nat.succ_pos 0) q3 (c := 343) (rfl)
  have q5 := prepend_eq (2 * t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q4 (c := 686 * t + 517) (by ring)
  have q6 := prepend_eq (3) (Nat.succ_pos 2) q5 (c := 2058 * t + 1894) (by ring)
  have q7 := prepend_eq (9) (Nat.succ_pos 8) q6 (c := 19208 * t + 17563) (by ring)
  have q8 := prepend_eq (98 * t + 89) (Nat.add_pos_right _ (Nat.succ_pos 88)) q7 (c := (1372 * t + 1251) ^ 2) (by ring)
  have q9 := prepend_eq (1) (Nat.succ_pos 0) q8 (c := (1372 * t + 1258) ^ 2) (by ring)
  exact ⟨by omega, by omega, s4.2.2.1, by rw [s4.2.2.2, q9.2.2.2]⟩

lemma aff7_mod343_229_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 1372 = 1258) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  obtain ⟨t, rfl⟩ : ∃ t, n = 1372 * t + 1258 := ⟨(n - 1258) / 1372, by omega⟩
  exact ⟨1372 * t + 1251, aff7_mod343_229 t⟩

lemma aff7_mod343_231 (t : ℕ) :
    1 ≤ (196 * t + 277) ∧ (196 * t + 277) ≤ (1372 * t + 1946) ∧ Nat.gcd (1372 * t + 1946) (196 * t + 277) = 1 ∧
    cfLen ((1372 * t + 1946) ^ 2) ((196 * t + 277) ^ 2) = 2 * cfLen (1372 * t + 1946) (196 * t + 277) := by
  have s0 := terminal (3) (by decide)
  have s1 := prepend_eq (1) (Nat.succ_pos 0) s0 (c := 4) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 7) (rfl)
  have s3 := prepend_eq (28 * t + 39) (Nat.add_pos_right _ (Nat.succ_pos 38)) s2 (c := 196 * t + 277) (by ring)
  have s4 := prepend_eq (7) (Nat.succ_pos 6) s3 (c := 1372 * t + 1946) (by ring)
  have q0 := terminal (7) (by decide)
  have q1 := prepend_eq (98 * t + 138) (Nat.add_pos_right _ (Nat.succ_pos 137)) q0 (c := 686 * t + 967) (by ring)
  have q2 := prepend_eq (1) (Nat.succ_pos 0) q1 (c := 686 * t + 974) (by ring)
  have q3 := prepend_eq (1) (Nat.succ_pos 0) q2 (c := 1372 * t + 1941) (by ring)
  have q4 := prepend_eq (1) (Nat.succ_pos 0) q3 (c := 2058 * t + 2915) (by ring)
  have q5 := prepend_eq (1) (Nat.succ_pos 0) q4 (c := 3430 * t + 4856) (by ring)
  have q6 := prepend_eq (4) (Nat.succ_pos 3) q5 (c := 15778 * t + 22339) (by ring)
  have q7 := prepend_eq (1) (Nat.succ_pos 0) q6 (c := 19208 * t + 27195) (by ring)
  have q8 := prepend_eq (2 * t + 2) (Nat.add_pos_right _ (Nat.succ_pos 1)) q7 (c := (196 * t + 277) ^ 2) (by ring)
  have q9 := prepend_eq (49) (Nat.succ_pos 48) q8 (c := (1372 * t + 1946) ^ 2) (by ring)
  exact ⟨by omega, by omega, s4.2.2.1, by rw [s4.2.2.2, q9.2.2.2]⟩

lemma aff7_mod343_231_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 1372 = 574) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h574 : n = 574
  · subst h574; exact ⟨27, by decide, by decide, by decide, by have hs : cfLen 574 27 = 4 := S 26 7 rfl (S 6 6 rfl (S 5 1 rfl (S 0 0 rfl (Z 1)))); have hq : cfLen 329476 729 = 8 := S 728 697 rfl (S 696 32 rfl (S 31 25 rfl (S 24 7 rfl (S 6 4 rfl (S 3 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))))))); change cfLen 329476 729 = 2 * cfLen 574 27; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 1372 * t + 1946 := ⟨(n - 1946) / 1372, by omega⟩
  exact ⟨196 * t + 277, aff7_mod343_231 t⟩

lemma aff7_mod343_234 (t : ℕ) :
    1 ≤ (1372 * t + 1599) ∧ (1372 * t + 1599) ≤ (1372 * t + 1606) ∧ Nat.gcd (1372 * t + 1606) (1372 * t + 1599) = 1 ∧
    cfLen ((1372 * t + 1606) ^ 2) ((1372 * t + 1599) ^ 2) = 2 * cfLen (1372 * t + 1606) (1372 * t + 1599) := by
  have s0 := terminal (3) (by decide)
  have s1 := prepend_eq (2) (Nat.succ_pos 1) s0 (c := 7) (rfl)
  have s2 := prepend_eq (196 * t + 228) (Nat.add_pos_right _ (Nat.succ_pos 227)) s1 (c := 1372 * t + 1599) (by ring)
  have s3 := prepend_eq (1) (Nat.succ_pos 0) s2 (c := 1372 * t + 1606) (by ring)
  have q0 := terminal (34) (by decide)
  have q1 := prepend_eq (3) (Nat.succ_pos 2) q0 (c := 103) (rfl)
  have q2 := prepend_eq (3) (Nat.succ_pos 2) q1 (c := 343) (rfl)
  have q3 := prepend_eq (2 * t + 2) (Nat.add_pos_right _ (Nat.succ_pos 1)) q2 (c := 686 * t + 789) (by ring)
  have q4 := prepend_eq (27) (Nat.succ_pos 26) q3 (c := 18522 * t + 21646) (by ring)
  have q5 := prepend_eq (1) (Nat.succ_pos 0) q4 (c := 19208 * t + 22435) (by ring)
  have q6 := prepend_eq (98 * t + 113) (Nat.add_pos_right _ (Nat.succ_pos 112)) q5 (c := (1372 * t + 1599) ^ 2) (by ring)
  have q7 := prepend_eq (1) (Nat.succ_pos 0) q6 (c := (1372 * t + 1606) ^ 2) (by ring)
  exact ⟨by omega, by omega, s3.2.2.1, by rw [s3.2.2.2, q7.2.2.2]⟩

lemma aff7_mod343_234_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 1372 = 234) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h234 : n = 234
  · subst h234; exact ⟨19, by decide, by decide, by decide, by have hs : cfLen 234 19 = 3 := S 18 6 rfl (S 5 1 rfl (S 0 0 rfl (Z 1))); have hq : cfLen 54756 361 = 6 := S 360 245 rfl (S 244 116 rfl (S 115 13 rfl (S 12 12 rfl (S 11 1 rfl (S 0 0 rfl (Z 1)))))); change cfLen 54756 361 = 2 * cfLen 234 19; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 1372 * t + 1606 := ⟨(n - 1606) / 1372, by omega⟩
  exact ⟨1372 * t + 1599, aff7_mod343_234 t⟩

lemma aff7_mod343_250 (t : ℕ) :
    1 ≤ (1372 * t + 1615) ∧ (1372 * t + 1615) ≤ (1372 * t + 1622) ∧ Nat.gcd (1372 * t + 1622) (1372 * t + 1615) = 1 ∧
    cfLen ((1372 * t + 1622) ^ 2) ((1372 * t + 1615) ^ 2) = 2 * cfLen (1372 * t + 1622) (1372 * t + 1615) := by
  have s0 := terminal (2) (by decide)
  have s1 := prepend_eq (2) (Nat.succ_pos 1) s0 (c := 5) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 7) (rfl)
  have s3 := prepend_eq (196 * t + 230) (Nat.add_pos_right _ (Nat.succ_pos 229)) s2 (c := 1372 * t + 1615) (by ring)
  have s4 := prepend_eq (1) (Nat.succ_pos 0) s3 (c := 1372 * t + 1622) (by ring)
  have q0 := terminal (2) (by decide)
  have q1 := prepend_eq (1) (Nat.succ_pos 0) q0 (c := 3) (rfl)
  have q2 := prepend_eq (1) (Nat.succ_pos 0) q1 (c := 5) (rfl)
  have q3 := prepend_eq (2) (Nat.succ_pos 1) q2 (c := 13) (rfl)
  have q4 := prepend_eq (26) (Nat.succ_pos 25) q3 (c := 343) (rfl)
  have q5 := prepend_eq (2 * t + 2) (Nat.add_pos_right _ (Nat.succ_pos 1)) q4 (c := 686 * t + 699) (by ring)
  have q6 := prepend_eq (3) (Nat.succ_pos 2) q5 (c := 2058 * t + 2440) (by ring)
  have q7 := prepend_eq (9) (Nat.succ_pos 8) q6 (c := 19208 * t + 22659) (by ring)
  have q8 := prepend_eq (98 * t + 115) (Nat.add_pos_right _ (Nat.succ_pos 114)) q7 (c := (1372 * t + 1615) ^ 2) (by ring)
  have q9 := prepend_eq (1) (Nat.succ_pos 0) q8 (c := (1372 * t + 1622) ^ 2) (by ring)
  exact ⟨by omega, by omega, s4.2.2.1, by rw [s4.2.2.2, q9.2.2.2]⟩

lemma aff7_mod343_250_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 1372 = 250) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h250 : n = 250
  · subst h250; exact ⟨19, by decide, by decide, by decide, by have hs : cfLen 250 19 = 3 := S 18 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1))); have hq : cfLen 62500 361 = 6 := S 360 47 rfl (S 46 32 rfl (S 31 15 rfl (S 14 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))); change cfLen 62500 361 = 2 * cfLen 250 19; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 1372 * t + 1622 := ⟨(n - 1622) / 1372, by omega⟩
  exact ⟨1372 * t + 1615, aff7_mod343_250 t⟩

lemma aff7_mod343_252 (t : ℕ) :
    1 ≤ (392 * t + 1051) ∧ (392 * t + 1051) ≤ (1372 * t + 3682) ∧ Nat.gcd (1372 * t + 3682) (392 * t + 1051) = 1 ∧
    cfLen ((1372 * t + 3682) ^ 2) ((392 * t + 1051) ^ 2) = 2 * cfLen (1372 * t + 3682) (392 * t + 1051) := by
  have s0 := terminal (3) (by decide)
  have s1 := prepend_eq (1) (Nat.succ_pos 0) s0 (c := 4) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 7) (rfl)
  have s3 := prepend_eq (28 * t + 74) (Nat.add_pos_right _ (Nat.succ_pos 73)) s2 (c := 196 * t + 522) (by ring)
  have s4 := prepend_eq (1) (Nat.succ_pos 0) s3 (c := 196 * t + 529) (by ring)
  have s5 := prepend_eq (1) (Nat.succ_pos 0) s4 (c := 392 * t + 1051) (by ring)
  have s6 := prepend_eq (3) (Nat.succ_pos 2) s5 (c := 1372 * t + 3682) (by ring)
  have q0 := terminal (12) (by decide)
  have q1 := prepend_eq (3) (Nat.succ_pos 2) q0 (c := 37) (rfl)
  have q2 := prepend_eq (1) (Nat.succ_pos 0) q1 (c := 49) (rfl)
  have q3 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q2 (c := 49 * t + 86) (by ring)
  have q4 := prepend_eq (1) (Nat.succ_pos 0) q3 (c := 49 * t + 135) (by ring)
  have q5 := prepend_eq (12) (Nat.succ_pos 11) q4 (c := 637 * t + 1706) (by ring)
  have q6 := prepend_eq (1) (Nat.succ_pos 0) q5 (c := 686 * t + 1841) (by ring)
  have q7 := prepend_eq (3) (Nat.succ_pos 2) q6 (c := 2695 * t + 7229) (by ring)
  have q8 := prepend_eq (13) (Nat.succ_pos 12) q7 (c := 35721 * t + 95818) (by ring)
  have q9 := prepend_eq (1) (Nat.succ_pos 0) q8 (c := 38416 * t + 103047) (by ring)
  have q10 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q9 (c := 38416 * t ^ 2 + 177184 * t + 198865) (by ring)
  have q11 := prepend_eq (1) (Nat.succ_pos 0) q10 (c := 38416 * t ^ 2 + 215600 * t + 301912) (by ring)
  have q12 := prepend_eq (3) (Nat.succ_pos 2) q11 (c := (392 * t + 1051) ^ 2) (by ring)
  have q13 := prepend_eq (12) (Nat.succ_pos 11) q12 (c := (1372 * t + 3682) ^ 2) (by ring)
  exact ⟨by omega, by omega, s6.2.2.1, by rw [s6.2.2.2, q13.2.2.2]⟩

lemma aff7_mod343_252_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 1372 = 938) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h938 : n = 938
  · subst h938; exact ⟨15, by decide, by decide, by decide, by have hs : cfLen 938 15 = 4 := S 14 8 rfl (S 7 7 rfl (S 6 1 rfl (S 0 0 rfl (Z 1)))); have hq : cfLen 879844 225 = 8 := S 224 94 rfl (S 93 37 rfl (S 36 20 rfl (S 19 17 rfl (S 16 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))); change cfLen 879844 225 = 2 * cfLen 938 15; rw [hs, hq]⟩
  by_cases h2310 : n = 2310
  · subst h2310; exact ⟨67, by decide, by decide, by decide, by have hs : cfLen 2310 67 = 5 := S 66 32 rfl (S 31 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1))))); have hq : cfLen 5336100 4489 = 10 := S 4488 3168 rfl (S 3167 1321 rfl (S 1320 526 rfl (S 525 269 rfl (S 268 257 rfl (S 256 12 rfl (S 11 5 rfl (S 4 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))))); change cfLen 5336100 4489 = 2 * cfLen 2310 67; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 1372 * t + 3682 := ⟨(n - 3682) / 1372, by omega⟩
  exact ⟨392 * t + 1051, aff7_mod343_252 t⟩

lemma aff7_mod343_280 (t : ℕ) :
    1 ≤ (196 * t + 137) ∧ (196 * t + 137) ≤ (1372 * t + 966) ∧ Nat.gcd (1372 * t + 966) (196 * t + 137) = 1 ∧
    cfLen ((1372 * t + 966) ^ 2) ((196 * t + 137) ^ 2) = 2 * cfLen (1372 * t + 966) (196 * t + 137) := by
  have s0 := terminal (3) (by decide)
  have s1 := prepend_eq (1) (Nat.succ_pos 0) s0 (c := 4) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 7) (rfl)
  have s3 := prepend_eq (28 * t + 19) (Nat.add_pos_right _ (Nat.succ_pos 18)) s2 (c := 196 * t + 137) (by ring)
  have s4 := prepend_eq (7) (Nat.succ_pos 6) s3 (c := 1372 * t + 966) (by ring)
  have q0 := terminal (3) (by decide)
  have q1 := prepend_eq (1) (Nat.succ_pos 0) q0 (c := 4) (rfl)
  have q2 := prepend_eq (1) (Nat.succ_pos 0) q1 (c := 7) (rfl)
  have q3 := prepend_eq (98 * t + 68) (Nat.add_pos_right _ (Nat.succ_pos 67)) q2 (c := 686 * t + 480) (by ring)
  have q4 := prepend_eq (5) (Nat.succ_pos 4) q3 (c := 3430 * t + 2407) (by ring)
  have q5 := prepend_eq (1) (Nat.succ_pos 0) q4 (c := 4116 * t + 2887) (by ring)
  have q6 := prepend_eq (1) (Nat.succ_pos 0) q5 (c := 7546 * t + 5294) (by ring)
  have q7 := prepend_eq (2) (Nat.succ_pos 1) q6 (c := 19208 * t + 13475) (by ring)
  have q8 := prepend_eq (2 * t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q7 (c := (196 * t + 137) ^ 2) (by ring)
  have q9 := prepend_eq (49) (Nat.succ_pos 48) q8 (c := (1372 * t + 966) ^ 2) (by ring)
  exact ⟨by omega, by omega, s4.2.2.1, by rw [s4.2.2.2, q9.2.2.2]⟩

lemma aff7_mod343_280_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 1372 = 966) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  obtain ⟨t, rfl⟩ : ∃ t, n = 1372 * t + 966 := ⟨(n - 966) / 1372, by omega⟩
  exact ⟨196 * t + 137, aff7_mod343_280 t⟩

lemma aff7_mod343_284 (t : ℕ) :
    1 ≤ (1372 * t + 2335) ∧ (1372 * t + 2335) ≤ (1372 * t + 2342) ∧ Nat.gcd (1372 * t + 2342) (1372 * t + 2335) = 1 ∧
    cfLen ((1372 * t + 2342) ^ 2) ((1372 * t + 2335) ^ 2) = 2 * cfLen (1372 * t + 2342) (1372 * t + 2335) := by
  have s0 := terminal (3) (by decide)
  have s1 := prepend_eq (1) (Nat.succ_pos 0) s0 (c := 4) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 7) (rfl)
  have s3 := prepend_eq (196 * t + 333) (Nat.add_pos_right _ (Nat.succ_pos 332)) s2 (c := 1372 * t + 2335) (by ring)
  have s4 := prepend_eq (1) (Nat.succ_pos 0) s3 (c := 1372 * t + 2342) (by ring)
  have q0 := terminal (19) (by decide)
  have q1 := prepend_eq (17) (Nat.succ_pos 16) q0 (c := 324) (rfl)
  have q2 := prepend_eq (1) (Nat.succ_pos 0) q1 (c := 343) (rfl)
  have q3 := prepend_eq (2 * t + 2) (Nat.add_pos_right _ (Nat.succ_pos 1)) q2 (c := 686 * t + 1010) (by ring)
  have q4 := prepend_eq (2) (Nat.succ_pos 1) q3 (c := 1372 * t + 2363) (by ring)
  have q5 := prepend_eq (6) (Nat.succ_pos 5) q4 (c := 8918 * t + 15188) (by ring)
  have q6 := prepend_eq (1) (Nat.succ_pos 0) q5 (c := 10290 * t + 17551) (by ring)
  have q7 := prepend_eq (1) (Nat.succ_pos 0) q6 (c := 19208 * t + 32739) (by ring)
  have q8 := prepend_eq (98 * t + 166) (Nat.add_pos_right _ (Nat.succ_pos 165)) q7 (c := (1372 * t + 2335) ^ 2) (by ring)
  have q9 := prepend_eq (1) (Nat.succ_pos 0) q8 (c := (1372 * t + 2342) ^ 2) (by ring)
  exact ⟨by omega, by omega, s4.2.2.1, by rw [s4.2.2.2, q9.2.2.2]⟩

lemma aff7_mod343_284_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 1372 = 970) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h970 : n = 970
  · subst h970; exact ⟨23, by decide, by decide, by decide, by have hs : cfLen 970 23 = 4 := S 22 4 rfl (S 3 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))); have hq : cfLen 940900 529 = 8 := S 528 338 rfl (S 337 191 rfl (S 190 147 rfl (S 146 44 rfl (S 43 15 rfl (S 14 14 rfl (S 13 1 rfl (S 0 0 rfl (Z 1)))))))); change cfLen 940900 529 = 2 * cfLen 970 23; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 1372 * t + 2342 := ⟨(n - 2342) / 1372, by omega⟩
  exact ⟨1372 * t + 2335, aff7_mod343_284 t⟩

lemma aff7_mod343_287 (t : ℕ) :
    1 ≤ (196 * t + 285) ∧ (196 * t + 285) ≤ (1372 * t + 2002) ∧ Nat.gcd (1372 * t + 2002) (196 * t + 285) = 1 ∧
    cfLen ((1372 * t + 2002) ^ 2) ((196 * t + 285) ^ 2) = 2 * cfLen (1372 * t + 2002) (196 * t + 285) := by
  have s0 := terminal (2) (by decide)
  have s1 := prepend_eq (2) (Nat.succ_pos 1) s0 (c := 5) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 7) (rfl)
  have s3 := prepend_eq (28 * t + 40) (Nat.add_pos_right _ (Nat.succ_pos 39)) s2 (c := 196 * t + 285) (by ring)
  have s4 := prepend_eq (7) (Nat.succ_pos 6) s3 (c := 1372 * t + 2002) (by ring)
  have q0 := terminal (12) (by decide)
  have q1 := prepend_eq (3) (Nat.succ_pos 2) q0 (c := 37) (rfl)
  have q2 := prepend_eq (1) (Nat.succ_pos 0) q1 (c := 49) (rfl)
  have q3 := prepend_eq (2 * t + 2) (Nat.add_pos_right _ (Nat.succ_pos 1)) q2 (c := 98 * t + 135) (by ring)
  have q4 := prepend_eq (6) (Nat.succ_pos 5) q3 (c := 588 * t + 859) (by ring)
  have q5 := prepend_eq (3) (Nat.succ_pos 2) q4 (c := 1862 * t + 2712) (by ring)
  have q6 := prepend_eq (9) (Nat.succ_pos 8) q5 (c := 17346 * t + 25267) (by ring)
  have q7 := prepend_eq (1) (Nat.succ_pos 0) q6 (c := 19208 * t + 27979) (by ring)
  have q8 := prepend_eq (2 * t + 2) (Nat.add_pos_right _ (Nat.succ_pos 1)) q7 (c := (196 * t + 285) ^ 2) (by ring)
  have q9 := prepend_eq (49) (Nat.succ_pos 48) q8 (c := (1372 * t + 2002) ^ 2) (by ring)
  exact ⟨by omega, by omega, s4.2.2.1, by rw [s4.2.2.2, q9.2.2.2]⟩

lemma aff7_mod343_287_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 1372 = 630) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h630 : n = 630
  · subst h630; exact ⟨19, by decide, by decide, by decide, by have hs : cfLen 630 19 = 3 := S 18 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1))); have hq : cfLen 396900 361 = 6 := S 360 161 rfl (S 160 39 rfl (S 38 5 rfl (S 4 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1)))))); change cfLen 396900 361 = 2 * cfLen 630 19; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 1372 * t + 2002 := ⟨(n - 2002) / 1372, by omega⟩
  exact ⟨196 * t + 285, aff7_mod343_287 t⟩

lemma aff7_mod343_291 (t : ℕ) :
    1 ≤ (1372 * t + 1999) ∧ (1372 * t + 1999) ≤ (1372 * t + 2006) ∧ Nat.gcd (1372 * t + 2006) (1372 * t + 1999) = 1 ∧
    cfLen ((1372 * t + 2006) ^ 2) ((1372 * t + 1999) ^ 2) = 2 * cfLen (1372 * t + 2006) (1372 * t + 1999) := by
  have s0 := terminal (3) (by decide)
  have s1 := prepend_eq (1) (Nat.succ_pos 0) s0 (c := 4) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 7) (rfl)
  have s3 := prepend_eq (196 * t + 285) (Nat.add_pos_right _ (Nat.succ_pos 284)) s2 (c := 1372 * t + 1999) (by ring)
  have s4 := prepend_eq (1) (Nat.succ_pos 0) s3 (c := 1372 * t + 2006) (by ring)
  have q0 := terminal (31) (by decide)
  have q1 := prepend_eq (5) (Nat.succ_pos 4) q0 (c := 156) (rfl)
  have q2 := prepend_eq (2) (Nat.succ_pos 1) q1 (c := 343) (rfl)
  have q3 := prepend_eq (2 * t + 2) (Nat.add_pos_right _ (Nat.succ_pos 1)) q2 (c := 686 * t + 842) (by ring)
  have q4 := prepend_eq (2) (Nat.succ_pos 1) q3 (c := 1372 * t + 2027) (by ring)
  have q5 := prepend_eq (6) (Nat.succ_pos 5) q4 (c := 8918 * t + 13004) (by ring)
  have q6 := prepend_eq (1) (Nat.succ_pos 0) q5 (c := 10290 * t + 15031) (by ring)
  have q7 := prepend_eq (1) (Nat.succ_pos 0) q6 (c := 19208 * t + 28035) (by ring)
  have q8 := prepend_eq (98 * t + 142) (Nat.add_pos_right _ (Nat.succ_pos 141)) q7 (c := (1372 * t + 1999) ^ 2) (by ring)
  have q9 := prepend_eq (1) (Nat.succ_pos 0) q8 (c := (1372 * t + 2006) ^ 2) (by ring)
  exact ⟨by omega, by omega, s4.2.2.1, by rw [s4.2.2.2, q9.2.2.2]⟩

lemma aff7_mod343_291_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 1372 = 634) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h634 : n = 634
  · subst h634; exact ⟨3, by decide, by decide, by decide, by have hs : cfLen 634 3 = 2 := S 2 1 rfl (S 0 0 rfl (Z 1)); have hq : cfLen 401956 9 = 4 := S 8 7 rfl (S 6 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))); change cfLen 401956 9 = 2 * cfLen 634 3; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 1372 * t + 2006 := ⟨(n - 2006) / 1372, by omega⟩
  exact ⟨1372 * t + 1999, aff7_mod343_291 t⟩

lemma aff7_mod343_322 (t : ℕ) :
    1 ≤ (196 * t + 243) ∧ (196 * t + 243) ≤ (1372 * t + 1694) ∧ Nat.gcd (1372 * t + 1694) (196 * t + 243) = 1 ∧
    cfLen ((1372 * t + 1694) ^ 2) ((196 * t + 243) ^ 2) = 2 * cfLen (1372 * t + 1694) (196 * t + 243) := by
  have s0 := terminal (2) (by decide)
  have s1 := prepend_eq (2) (Nat.succ_pos 1) s0 (c := 5) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 7) (rfl)
  have s3 := prepend_eq (28 * t + 33) (Nat.add_pos_right _ (Nat.succ_pos 32)) s2 (c := 196 * t + 236) (by ring)
  have s4 := prepend_eq (1) (Nat.succ_pos 0) s3 (c := 196 * t + 243) (by ring)
  have s5 := prepend_eq (6) (Nat.succ_pos 5) s4 (c := 1372 * t + 1694) (by ring)
  have q0 := terminal (3) (by decide)
  have q1 := prepend_eq (1) (Nat.succ_pos 0) q0 (c := 4) (rfl)
  have q2 := prepend_eq (3) (Nat.succ_pos 2) q1 (c := 15) (rfl)
  have q3 := prepend_eq (3) (Nat.succ_pos 2) q2 (c := 49) (rfl)
  have q4 := prepend_eq (2 * t + 2) (Nat.add_pos_right _ (Nat.succ_pos 1)) q3 (c := 98 * t + 113) (by ring)
  have q5 := prepend_eq (5) (Nat.succ_pos 4) q4 (c := 490 * t + 614) (by ring)
  have q6 := prepend_eq (1) (Nat.succ_pos 0) q5 (c := 588 * t + 727) (by ring)
  have q7 := prepend_eq (15) (Nat.succ_pos 14) q6 (c := 9310 * t + 11519) (by ring)
  have q8 := prepend_eq (2) (Nat.succ_pos 1) q7 (c := 19208 * t + 23765) (by ring)
  have q9 := prepend_eq (2 * t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q8 (c := 38416 * t ^ 2 + 76048 * t + 35284) (by ring)
  have q10 := prepend_eq (1) (Nat.succ_pos 0) q9 (c := (196 * t + 243) ^ 2) (by ring)
  have q11 := prepend_eq (48) (Nat.succ_pos 47) q10 (c := (1372 * t + 1694) ^ 2) (by ring)
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

lemma aff7_mod343_322_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 1372 = 322) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h322 : n = 322
  · subst h322; exact ⟨17, by decide, by decide, by decide, by have hs : cfLen 322 17 = 3 := S 16 16 rfl (S 15 1 rfl (S 0 0 rfl (Z 1))); have hq : cfLen 103684 289 = 6 := S 288 222 rfl (S 221 67 rfl (S 66 21 rfl (S 20 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1)))))); change cfLen 103684 289 = 2 * cfLen 322 17; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 1372 * t + 1694 := ⟨(n - 1694) / 1372, by omega⟩
  exact ⟨196 * t + 243, aff7_mod343_322 t⟩

lemma aff7_mod343_327 (t : ℕ) :
    1 ≤ (1372 * t + 2035) ∧ (1372 * t + 2035) ≤ (1372 * t + 2042) ∧ Nat.gcd (1372 * t + 2042) (1372 * t + 2035) = 1 ∧
    cfLen ((1372 * t + 2042) ^ 2) ((1372 * t + 2035) ^ 2) = 2 * cfLen (1372 * t + 2042) (1372 * t + 2035) := by
  have s0 := terminal (2) (by decide)
  have s1 := prepend_eq (2) (Nat.succ_pos 1) s0 (c := 5) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 7) (rfl)
  have s3 := prepend_eq (196 * t + 290) (Nat.add_pos_right _ (Nat.succ_pos 289)) s2 (c := 1372 * t + 2035) (by ring)
  have s4 := prepend_eq (1) (Nat.succ_pos 0) s3 (c := 1372 * t + 2042) (by ring)
  have q0 := terminal (17) (by decide)
  have q1 := prepend_eq (6) (Nat.succ_pos 5) q0 (c := 103) (rfl)
  have q2 := prepend_eq (1) (Nat.succ_pos 0) q1 (c := 120) (rfl)
  have q3 := prepend_eq (1) (Nat.succ_pos 0) q2 (c := 223) (rfl)
  have q4 := prepend_eq (1) (Nat.succ_pos 0) q3 (c := 343) (rfl)
  have q5 := prepend_eq (2 * t + 2) (Nat.add_pos_right _ (Nat.succ_pos 1)) q4 (c := 686 * t + 909) (by ring)
  have q6 := prepend_eq (3) (Nat.succ_pos 2) q5 (c := 2058 * t + 3070) (by ring)
  have q7 := prepend_eq (9) (Nat.succ_pos 8) q6 (c := 19208 * t + 28539) (by ring)
  have q8 := prepend_eq (98 * t + 145) (Nat.add_pos_right _ (Nat.succ_pos 144)) q7 (c := (1372 * t + 2035) ^ 2) (by ring)
  have q9 := prepend_eq (1) (Nat.succ_pos 0) q8 (c := (1372 * t + 2042) ^ 2) (by ring)
  exact ⟨by omega, by omega, s4.2.2.1, by rw [s4.2.2.2, q9.2.2.2]⟩

lemma aff7_mod343_327_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 1372 = 670) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h670 : n = 670
  · subst h670; exact ⟨3, by decide, by decide, by decide, by have hs : cfLen 670 3 = 2 := S 2 1 rfl (S 0 0 rfl (Z 1)); have hq : cfLen 448900 9 = 4 := S 8 7 rfl (S 6 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))); change cfLen 448900 9 = 2 * cfLen 670 3; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 1372 * t + 2042 := ⟨(n - 2042) / 1372, by omega⟩
  exact ⟨1372 * t + 2035, aff7_mod343_327 t⟩

lemma aff7_mod343_336 (t : ℕ) :
    1 ≤ (196 * t + 145) ∧ (196 * t + 145) ≤ (1372 * t + 1022) ∧ Nat.gcd (1372 * t + 1022) (196 * t + 145) = 1 ∧
    cfLen ((1372 * t + 1022) ^ 2) ((196 * t + 145) ^ 2) = 2 * cfLen (1372 * t + 1022) (196 * t + 145) := by
  have s0 := terminal (2) (by decide)
  have s1 := prepend_eq (2) (Nat.succ_pos 1) s0 (c := 5) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 7) (rfl)
  have s3 := prepend_eq (28 * t + 20) (Nat.add_pos_right _ (Nat.succ_pos 19)) s2 (c := 196 * t + 145) (by ring)
  have s4 := prepend_eq (7) (Nat.succ_pos 6) s3 (c := 1372 * t + 1022) (by ring)
  have q0 := terminal (4) (by decide)
  have q1 := prepend_eq (2) (Nat.succ_pos 1) q0 (c := 9) (rfl)
  have q2 := prepend_eq (5) (Nat.succ_pos 4) q1 (c := 49) (rfl)
  have q3 := prepend_eq (2 * t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q2 (c := 98 * t + 58) (by ring)
  have q4 := prepend_eq (3) (Nat.succ_pos 2) q3 (c := 294 * t + 223) (by ring)
  have q5 := prepend_eq (3) (Nat.succ_pos 2) q4 (c := 980 * t + 727) (by ring)
  have q6 := prepend_eq (9) (Nat.succ_pos 8) q5 (c := 9114 * t + 6766) (by ring)
  have q7 := prepend_eq (2) (Nat.succ_pos 1) q6 (c := 19208 * t + 14259) (by ring)
  have q8 := prepend_eq (2 * t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q7 (c := (196 * t + 145) ^ 2) (by ring)
  have q9 := prepend_eq (49) (Nat.succ_pos 48) q8 (c := (1372 * t + 1022) ^ 2) (by ring)
  exact ⟨by omega, by omega, s4.2.2.1, by rw [s4.2.2.2, q9.2.2.2]⟩

lemma aff7_mod343_336_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 1372 = 1022) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  obtain ⟨t, rfl⟩ : ∃ t, n = 1372 * t + 1022 := ⟨(n - 1022) / 1372, by omega⟩
  exact ⟨196 * t + 145, aff7_mod343_336 t⟩

lemma aff30_256_30 (t : ℕ) :
    1 ≤ (128 * t + 147) ∧ (128 * t + 147) ≤ (256 * t + 286) ∧ Nat.gcd (256 * t + 286) (128 * t + 147) = 1 ∧
    cfLen ((256 * t + 286) ^ 2) ((128 * t + 147) ^ 2) = 2 * cfLen (256 * t + 286) (128 * t + 147) := by
  have s0 := terminal (2) (by decide)
  have s1 := prepend_eq (1) (Nat.succ_pos 0) s0 (c := 3) (rfl)
  have s2 := prepend_eq (2) (Nat.succ_pos 1) s1 (c := 8) (rfl)
  have s3 := prepend_eq (16 * t + 17) (Nat.add_pos_right _ (Nat.succ_pos 16)) s2 (c := 128 * t + 139) (by ring)
  have s4 := prepend_eq (1) (Nat.succ_pos 0) s3 (c := 128 * t + 147) (by ring)
  have s5 := prepend_eq (1) (Nat.succ_pos 0) s4 (c := 256 * t + 286) (by ring)
  have q0 := terminal (2) (by decide)
  have q1 := prepend_eq (1) (Nat.succ_pos 0) q0 (c := 3) (rfl)
  have q2 := prepend_eq (1) (Nat.succ_pos 0) q1 (c := 5) (rfl)
  have q3 := prepend_eq (25) (Nat.succ_pos 24) q2 (c := 128) (rfl)
  have q4 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q3 (c := 128 * t + 133) (by ring)
  have q5 := prepend_eq (10) (Nat.succ_pos 9) q4 (c := 1280 * t + 1458) (by ring)
  have q6 := prepend_eq (1) (Nat.succ_pos 0) q5 (c := 1408 * t + 1591) (by ring)
  have q7 := prepend_eq (1) (Nat.succ_pos 0) q6 (c := 2688 * t + 3049) (by ring)
  have q8 := prepend_eq (1) (Nat.succ_pos 0) q7 (c := 4096 * t + 4640) (by ring)
  have q9 := prepend_eq (4 * t + 3) (Nat.add_pos_right _ (Nat.succ_pos 2)) q8 (c := 16384 * t ^ 2 + 33536 * t + 16969) (by ring)
  have q10 := prepend_eq (1) (Nat.succ_pos 0) q9 (c := (128 * t + 147) ^ 2) (by ring)
  have q11 := prepend_eq (3) (Nat.succ_pos 2) q10 (c := (256 * t + 286) ^ 2) (by ring)
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

lemma aff30_256_30_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 256 = 30) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  obtain ⟨t, rfl⟩ : ∃ t, n = 256 * t + 286 := ⟨(n - 286) / 256, by omega⟩
  exact ⟨128 * t + 147, aff30_256_30 t⟩

lemma aff30_256_62 (t : ℕ) :
    1 ≤ (128 * t + 291) ∧ (128 * t + 291) ≤ (256 * t + 574) ∧ Nat.gcd (256 * t + 574) (128 * t + 291) = 1 ∧
    cfLen ((256 * t + 574) ^ 2) ((128 * t + 291) ^ 2) = 2 * cfLen (256 * t + 574) (128 * t + 291) := by
  have s0 := terminal (2) (by decide)
  have s1 := prepend_eq (1) (Nat.succ_pos 0) s0 (c := 3) (rfl)
  have s2 := prepend_eq (2) (Nat.succ_pos 1) s1 (c := 8) (rfl)
  have s3 := prepend_eq (16 * t + 35) (Nat.add_pos_right _ (Nat.succ_pos 34)) s2 (c := 128 * t + 283) (by ring)
  have s4 := prepend_eq (1) (Nat.succ_pos 0) s3 (c := 128 * t + 291) (by ring)
  have s5 := prepend_eq (1) (Nat.succ_pos 0) s4 (c := 256 * t + 574) (by ring)
  have q0 := terminal (42) (by decide)
  have q1 := prepend_eq (1) (Nat.succ_pos 0) q0 (c := 43) (rfl)
  have q2 := prepend_eq (1) (Nat.succ_pos 0) q1 (c := 85) (rfl)
  have q3 := prepend_eq (1) (Nat.succ_pos 0) q2 (c := 128) (rfl)
  have q4 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q3 (c := 128 * t + 213) (by ring)
  have q5 := prepend_eq (1) (Nat.succ_pos 0) q4 (c := 128 * t + 341) (by ring)
  have q6 := prepend_eq (1) (Nat.succ_pos 0) q5 (c := 256 * t + 554) (by ring)
  have q7 := prepend_eq (2) (Nat.succ_pos 1) q6 (c := 640 * t + 1449) (by ring)
  have q8 := prepend_eq (6) (Nat.succ_pos 5) q7 (c := 4096 * t + 9248) (by ring)
  have q9 := prepend_eq (4 * t + 8) (Nat.add_pos_right _ (Nat.succ_pos 7)) q8 (c := 16384 * t ^ 2 + 70400 * t + 75433) (by ring)
  have q10 := prepend_eq (1) (Nat.succ_pos 0) q9 (c := (128 * t + 291) ^ 2) (by ring)
  have q11 := prepend_eq (3) (Nat.succ_pos 2) q10 (c := (256 * t + 574) ^ 2) (by ring)
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

lemma aff30_256_62_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 256 = 62) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h318 : n = 318
  · subst h318; exact ⟨35, by decide, by decide, by decide, by have hs : cfLen 318 35 = 4 := S 34 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))); have hq : cfLen 101124 1225 = 8 := S 1224 674 rfl (S 673 551 rfl (S 550 123 rfl (S 122 59 rfl (S 58 5 rfl (S 4 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1)))))))); change cfLen 101124 1225 = 2 * cfLen 318 35; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 256 * t + 574 := ⟨(n - 574) / 256, by omega⟩
  exact ⟨128 * t + 291, aff30_256_62 t⟩

lemma aff30_256_190 (t : ℕ) :
    1 ≤ (128 * t + 219) ∧ (128 * t + 219) ≤ (256 * t + 446) ∧ Nat.gcd (256 * t + 446) (128 * t + 219) = 1 ∧
    cfLen ((256 * t + 446) ^ 2) ((128 * t + 219) ^ 2) = 2 * cfLen (256 * t + 446) (128 * t + 219) := by
  have s0 := terminal (2) (by decide)
  have s1 := prepend_eq (1) (Nat.succ_pos 0) s0 (c := 3) (rfl)
  have s2 := prepend_eq (2) (Nat.succ_pos 1) s1 (c := 8) (rfl)
  have s3 := prepend_eq (16 * t + 27) (Nat.add_pos_right _ (Nat.succ_pos 26)) s2 (c := 128 * t + 219) (by ring)
  have s4 := prepend_eq (2) (Nat.succ_pos 1) s3 (c := 256 * t + 446) (by ring)
  have q0 := terminal (128) (by decide)
  have q1 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q0 (c := 128 * t + 129) (by ring)
  have q2 := prepend_eq (1) (Nat.succ_pos 0) q1 (c := 128 * t + 257) (by ring)
  have q3 := prepend_eq (2) (Nat.succ_pos 1) q2 (c := 384 * t + 643) (by ring)
  have q4 := prepend_eq (1) (Nat.succ_pos 0) q3 (c := 512 * t + 900) (by ring)
  have q5 := prepend_eq (1) (Nat.succ_pos 0) q4 (c := 896 * t + 1543) (by ring)
  have q6 := prepend_eq (3) (Nat.succ_pos 2) q5 (c := 3200 * t + 5529) (by ring)
  have q7 := prepend_eq (1) (Nat.succ_pos 0) q6 (c := 4096 * t + 7072) (by ring)
  have q8 := prepend_eq (4 * t + 6) (Nat.add_pos_right _ (Nat.succ_pos 5)) q7 (c := (128 * t + 219) ^ 2) (by ring)
  have q9 := prepend_eq (4) (Nat.succ_pos 3) q8 (c := (256 * t + 446) ^ 2) (by ring)
  exact ⟨by omega, by omega, s4.2.2.1, by rw [s4.2.2.2, q9.2.2.2]⟩

lemma aff30_256_190_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 256 = 190) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h190 : n = 190
  · subst h190; exact ⟨17, by decide, by decide, by decide, by have hs : cfLen 190 17 = 4 := S 16 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))); have hq : cfLen 36100 289 = 8 := S 288 264 rfl (S 263 25 rfl (S 24 14 rfl (S 13 11 rfl (S 10 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))); change cfLen 36100 289 = 2 * cfLen 190 17; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 256 * t + 446 := ⟨(n - 446) / 256, by omega⟩
  exact ⟨128 * t + 219, aff30_256_190 t⟩

lemma aff30_2048_158 (t : ℕ) :
    1 ≤ (1024 * t + 2119) ∧ (1024 * t + 2119) ≤ (2048 * t + 4254) ∧ Nat.gcd (2048 * t + 4254) (1024 * t + 2119) = 1 ∧
    cfLen ((2048 * t + 4254) ^ 2) ((1024 * t + 2119) ^ 2) = 2 * cfLen (2048 * t + 4254) (1024 * t + 2119) := by
  have s0 := terminal (2) (by decide)
  have s1 := prepend_eq (3) (Nat.succ_pos 2) s0 (c := 7) (rfl)
  have s2 := prepend_eq (2) (Nat.succ_pos 1) s1 (c := 16) (rfl)
  have s3 := prepend_eq (64 * t + 132) (Nat.add_pos_right _ (Nat.succ_pos 131)) s2 (c := 1024 * t + 2119) (by ring)
  have s4 := prepend_eq (2) (Nat.succ_pos 1) s3 (c := 2048 * t + 4254) (by ring)
  have q0 := terminal (20) (by decide)
  have q1 := prepend_eq (12) (Nat.succ_pos 11) q0 (c := 241) (rfl)
  have q2 := prepend_eq (1) (Nat.succ_pos 0) q1 (c := 261) (rfl)
  have q3 := prepend_eq (2) (Nat.succ_pos 1) q2 (c := 763) (rfl)
  have q4 := prepend_eq (1) (Nat.succ_pos 0) q3 (c := 1024) (rfl)
  have q5 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q4 (c := 1024 * t + 1787) (by ring)
  have q6 := prepend_eq (3) (Nat.succ_pos 2) q5 (c := 3072 * t + 6385) (by ring)
  have q7 := prepend_eq (21) (Nat.succ_pos 20) q6 (c := 65536 * t + 135872) (by ring)
  have q8 := prepend_eq (16 * t + 33) (Nat.add_pos_right _ (Nat.succ_pos 32)) q7 (c := (1024 * t + 2119) ^ 2) (by ring)
  have q9 := prepend_eq (4) (Nat.succ_pos 3) q8 (c := (2048 * t + 4254) ^ 2) (by ring)
  exact ⟨by omega, by omega, s4.2.2.1, by rw [s4.2.2.2, q9.2.2.2]⟩

lemma aff30_2048_158_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 2048 = 158) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h158 : n = 158
  · subst h158; exact ⟨17, by decide, by decide, by decide, by have hs : cfLen 158 17 = 4 := S 16 5 rfl (S 4 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))); have hq : cfLen 24964 289 = 8 := S 288 110 rfl (S 109 69 rfl (S 68 41 rfl (S 40 28 rfl (S 27 13 rfl (S 12 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))); change cfLen 24964 289 = 2 * cfLen 158 17; rw [hs, hq]⟩
  by_cases h2206 : n = 2206
  · subst h2206; exact ⟨19, by decide, by decide, by decide, by have hs : cfLen 2206 19 = 3 := S 18 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1))); have hq : cfLen 4866436 361 = 6 := S 360 156 rfl (S 155 49 rfl (S 48 9 rfl (S 8 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1)))))); change cfLen 4866436 361 = 2 * cfLen 2206 19; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 2048 * t + 4254 := ⟨(n - 4254) / 2048, by omega⟩
  exact ⟨1024 * t + 2119, aff30_2048_158 t⟩

lemma aff30_2048_478 (t : ℕ) :
    1 ≤ (1024 * t + 1271) ∧ (1024 * t + 1271) ≤ (2048 * t + 2526) ∧ Nat.gcd (2048 * t + 2526) (1024 * t + 1271) = 1 ∧
    cfLen ((2048 * t + 2526) ^ 2) ((1024 * t + 1271) ^ 2) = 2 * cfLen (2048 * t + 2526) (1024 * t + 1271) := by
  have s0 := terminal (2) (by decide)
  have s1 := prepend_eq (3) (Nat.succ_pos 2) s0 (c := 7) (rfl)
  have s2 := prepend_eq (2) (Nat.succ_pos 1) s1 (c := 16) (rfl)
  have s3 := prepend_eq (64 * t + 78) (Nat.add_pos_right _ (Nat.succ_pos 77)) s2 (c := 1024 * t + 1255) (by ring)
  have s4 := prepend_eq (1) (Nat.succ_pos 0) s3 (c := 1024 * t + 1271) (by ring)
  have s5 := prepend_eq (1) (Nat.succ_pos 0) s4 (c := 2048 * t + 2526) (by ring)
  have q0 := terminal (8) (by decide)
  have q1 := prepend_eq (1) (Nat.succ_pos 0) q0 (c := 9) (rfl)
  have q2 := prepend_eq (3) (Nat.succ_pos 2) q1 (c := 35) (rfl)
  have q3 := prepend_eq (29) (Nat.succ_pos 28) q2 (c := 1024) (rfl)
  have q4 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q3 (c := 1024 * t + 1059) (by ring)
  have q5 := prepend_eq (4) (Nat.succ_pos 3) q4 (c := 4096 * t + 5260) (by ring)
  have q6 := prepend_eq (1) (Nat.succ_pos 0) q5 (c := 5120 * t + 6319) (by ring)
  have q7 := prepend_eq (11) (Nat.succ_pos 10) q6 (c := 60416 * t + 74769) (by ring)
  have q8 := prepend_eq (1) (Nat.succ_pos 0) q7 (c := 65536 * t + 81088) (by ring)
  have q9 := prepend_eq (16 * t + 18) (Nat.add_pos_right _ (Nat.succ_pos 17)) q8 (c := 1048576 * t ^ 2 + 2537472 * t + 1534353) (by ring)
  have q10 := prepend_eq (1) (Nat.succ_pos 0) q9 (c := (1024 * t + 1271) ^ 2) (by ring)
  have q11 := prepend_eq (3) (Nat.succ_pos 2) q10 (c := (2048 * t + 2526) ^ 2) (by ring)
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

lemma aff30_2048_478_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 2048 = 478) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h478 : n = 478
  · subst h478; exact ⟨11, by decide, by decide, by decide, by have hs : cfLen 478 11 = 3 := S 10 5 rfl (S 4 1 rfl (S 0 0 rfl (Z 1))); have hq : cfLen 228484 121 = 6 := S 120 36 rfl (S 35 13 rfl (S 12 10 rfl (S 9 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))))); change cfLen 228484 121 = 2 * cfLen 478 11; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 2048 * t + 2526 := ⟨(n - 2526) / 2048, by omega⟩
  exact ⟨1024 * t + 1271, aff30_2048_478 t⟩

lemma aff30_2048_510 (t : ℕ) :
    1 ≤ (1024 * t + 2311) ∧ (1024 * t + 2311) ≤ (2048 * t + 4606) ∧ Nat.gcd (2048 * t + 4606) (1024 * t + 2311) = 1 ∧
    cfLen ((2048 * t + 4606) ^ 2) ((1024 * t + 2311) ^ 2) = 2 * cfLen (2048 * t + 4606) (1024 * t + 2311) := by
  have s0 := terminal (2) (by decide)
  have s1 := prepend_eq (3) (Nat.succ_pos 2) s0 (c := 7) (rfl)
  have s2 := prepend_eq (2) (Nat.succ_pos 1) s1 (c := 16) (rfl)
  have s3 := prepend_eq (64 * t + 143) (Nat.add_pos_right _ (Nat.succ_pos 142)) s2 (c := 1024 * t + 2295) (by ring)
  have s4 := prepend_eq (1) (Nat.succ_pos 0) s3 (c := 1024 * t + 2311) (by ring)
  have s5 := prepend_eq (1) (Nat.succ_pos 0) s4 (c := 2048 * t + 4606) (by ring)
  have q0 := terminal (204) (by decide)
  have q1 := prepend_eq (1) (Nat.succ_pos 0) q0 (c := 205) (rfl)
  have q2 := prepend_eq (3) (Nat.succ_pos 2) q1 (c := 819) (rfl)
  have q3 := prepend_eq (1) (Nat.succ_pos 0) q2 (c := 1024) (rfl)
  have q4 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q3 (c := 1024 * t + 1843) (by ring)
  have q5 := prepend_eq (2) (Nat.succ_pos 1) q4 (c := 2048 * t + 4710) (by ring)
  have q6 := prepend_eq (4) (Nat.succ_pos 3) q5 (c := 9216 * t + 20683) (by ring)
  have q7 := prepend_eq (1) (Nat.succ_pos 0) q6 (c := 11264 * t + 25393) (by ring)
  have q8 := prepend_eq (5) (Nat.succ_pos 4) q7 (c := 65536 * t + 147648) (by ring)
  have q9 := prepend_eq (16 * t + 35) (Nat.add_pos_right _ (Nat.succ_pos 34)) q8 (c := 1048576 * t ^ 2 + 4667392 * t + 5193073) (by ring)
  have q10 := prepend_eq (1) (Nat.succ_pos 0) q9 (c := (1024 * t + 2311) ^ 2) (by ring)
  have q11 := prepend_eq (3) (Nat.succ_pos 2) q10 (c := (2048 * t + 4606) ^ 2) (by ring)
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

lemma aff30_2048_510_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 2048 = 510) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h510 : n = 510
  · subst h510; exact ⟨83, by decide, by decide, by decide, by have hs : cfLen 510 83 = 4 := S 82 12 rfl (S 11 11 rfl (S 10 1 rfl (S 0 0 rfl (Z 1)))); have hq : cfLen 260100 6889 = 8 := S 6888 5207 rfl (S 5206 1682 rfl (S 1681 161 rfl (S 160 72 rfl (S 71 17 rfl (S 16 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1)))))))); change cfLen 260100 6889 = 2 * cfLen 510 83; rw [hs, hq]⟩
  by_cases h2558 : n = 2558
  · subst h2558; exact ⟨21, by decide, by decide, by decide, by have hs : cfLen 2558 21 = 4 := S 20 17 rfl (S 16 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1)))); have hq : cfLen 6543364 441 = 8 := S 440 247 rfl (S 246 194 rfl (S 193 53 rfl (S 52 35 rfl (S 34 18 rfl (S 17 17 rfl (S 16 1 rfl (S 0 0 rfl (Z 1)))))))); change cfLen 6543364 441 = 2 * cfLen 2558 21; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 2048 * t + 4606 := ⟨(n - 4606) / 2048, by omega⟩
  exact ⟨1024 * t + 2311, aff30_2048_510 t⟩

lemma aff30_2048_1022 (t : ℕ) :
    1 ≤ (1024 * t + 1543) ∧ (1024 * t + 1543) ≤ (2048 * t + 3070) ∧ Nat.gcd (2048 * t + 3070) (1024 * t + 1543) = 1 ∧
    cfLen ((2048 * t + 3070) ^ 2) ((1024 * t + 1543) ^ 2) = 2 * cfLen (2048 * t + 3070) (1024 * t + 1543) := by
  have s0 := terminal (2) (by decide)
  have s1 := prepend_eq (3) (Nat.succ_pos 2) s0 (c := 7) (rfl)
  have s2 := prepend_eq (2) (Nat.succ_pos 1) s1 (c := 16) (rfl)
  have s3 := prepend_eq (64 * t + 95) (Nat.add_pos_right _ (Nat.succ_pos 94)) s2 (c := 1024 * t + 1527) (by ring)
  have s4 := prepend_eq (1) (Nat.succ_pos 0) s3 (c := 1024 * t + 1543) (by ring)
  have s5 := prepend_eq (1) (Nat.succ_pos 0) s4 (c := 2048 * t + 3070) (by ring)
  have q0 := terminal (3) (by decide)
  have q1 := prepend_eq (1) (Nat.succ_pos 0) q0 (c := 4) (rfl)
  have q2 := prepend_eq (12) (Nat.succ_pos 11) q1 (c := 51) (rfl)
  have q3 := prepend_eq (20) (Nat.succ_pos 19) q2 (c := 1024) (rfl)
  have q4 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q3 (c := 1024 * t + 1075) (by ring)
  have q5 := prepend_eq (2) (Nat.succ_pos 1) q4 (c := 2048 * t + 3174) (by ring)
  have q6 := prepend_eq (4) (Nat.succ_pos 3) q5 (c := 9216 * t + 13771) (by ring)
  have q7 := prepend_eq (1) (Nat.succ_pos 0) q6 (c := 11264 * t + 16945) (by ring)
  have q8 := prepend_eq (5) (Nat.succ_pos 4) q7 (c := 65536 * t + 98496) (by ring)
  have q9 := prepend_eq (16 * t + 23) (Nat.add_pos_right _ (Nat.succ_pos 22)) q8 (c := 1048576 * t ^ 2 + 3094528 * t + 2282353) (by ring)
  have q10 := prepend_eq (1) (Nat.succ_pos 0) q9 (c := (1024 * t + 1543) ^ 2) (by ring)
  have q11 := prepend_eq (3) (Nat.succ_pos 2) q10 (c := (2048 * t + 3070) ^ 2) (by ring)
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

lemma aff30_2048_1022_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 2048 = 1022) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h1022 : n = 1022
  · subst h1022; exact ⟨39, by decide, by decide, by decide, by have hs : cfLen 1022 39 = 4 := S 38 8 rfl (S 7 7 rfl (S 6 1 rfl (S 0 0 rfl (Z 1)))); have hq : cfLen 1044484 1521 = 8 := S 1520 1078 rfl (S 1077 443 rfl (S 442 192 rfl (S 191 59 rfl (S 58 15 rfl (S 14 14 rfl (S 13 1 rfl (S 0 0 rfl (Z 1)))))))); change cfLen 1044484 1521 = 2 * cfLen 1022 39; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 2048 * t + 3070 := ⟨(n - 3070) / 2048, by omega⟩
  exact ⟨1024 * t + 1543, aff30_2048_1022 t⟩

lemma aff30_2048_1374 (t : ℕ) :
    1 ≤ (1024 * t + 1719) ∧ (1024 * t + 1719) ≤ (2048 * t + 3422) ∧ Nat.gcd (2048 * t + 3422) (1024 * t + 1719) = 1 ∧
    cfLen ((2048 * t + 3422) ^ 2) ((1024 * t + 1719) ^ 2) = 2 * cfLen (2048 * t + 3422) (1024 * t + 1719) := by
  have s0 := terminal (2) (by decide)
  have s1 := prepend_eq (3) (Nat.succ_pos 2) s0 (c := 7) (rfl)
  have s2 := prepend_eq (2) (Nat.succ_pos 1) s1 (c := 16) (rfl)
  have s3 := prepend_eq (64 * t + 106) (Nat.add_pos_right _ (Nat.succ_pos 105)) s2 (c := 1024 * t + 1703) (by ring)
  have s4 := prepend_eq (1) (Nat.succ_pos 0) s3 (c := 1024 * t + 1719) (by ring)
  have s5 := prepend_eq (1) (Nat.succ_pos 0) s4 (c := 2048 * t + 3422) (by ring)
  have q0 := terminal (19) (by decide)
  have q1 := prepend_eq (3) (Nat.succ_pos 2) q0 (c := 58) (rfl)
  have q2 := prepend_eq (8) (Nat.succ_pos 7) q1 (c := 483) (rfl)
  have q3 := prepend_eq (2) (Nat.succ_pos 1) q2 (c := 1024) (rfl)
  have q4 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q3 (c := 1024 * t + 1507) (by ring)
  have q5 := prepend_eq (4) (Nat.succ_pos 3) q4 (c := 4096 * t + 7052) (by ring)
  have q6 := prepend_eq (1) (Nat.succ_pos 0) q5 (c := 5120 * t + 8559) (by ring)
  have q7 := prepend_eq (11) (Nat.succ_pos 10) q6 (c := 60416 * t + 101201) (by ring)
  have q8 := prepend_eq (1) (Nat.succ_pos 0) q7 (c := 65536 * t + 109760) (by ring)
  have q9 := prepend_eq (16 * t + 25) (Nat.add_pos_right _ (Nat.succ_pos 24)) q8 (c := 1048576 * t ^ 2 + 3454976 * t + 2845201) (by ring)
  have q10 := prepend_eq (1) (Nat.succ_pos 0) q9 (c := (1024 * t + 1719) ^ 2) (by ring)
  have q11 := prepend_eq (3) (Nat.succ_pos 2) q10 (c := (2048 * t + 3422) ^ 2) (by ring)
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

lemma aff30_2048_1374_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 2048 = 1374) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h1374 : n = 1374
  · subst h1374; exact ⟨31, by decide, by decide, by decide, by have hs : cfLen 1374 31 = 3 := S 30 10 rfl (S 9 1 rfl (S 0 0 rfl (Z 1))); have hq : cfLen 1887876 961 = 6 := S 960 472 rfl (S 471 17 rfl (S 16 13 rfl (S 12 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1)))))); change cfLen 1887876 961 = 2 * cfLen 1374 31; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 2048 * t + 3422 := ⟨(n - 3422) / 2048, by omega⟩
  exact ⟨1024 * t + 1719, aff30_2048_1374 t⟩

lemma aff30_2048_1438 (t : ℕ) :
    1 ≤ (1024 * t + 1751) ∧ (1024 * t + 1751) ≤ (2048 * t + 3486) ∧ Nat.gcd (2048 * t + 3486) (1024 * t + 1751) = 1 ∧
    cfLen ((2048 * t + 3486) ^ 2) ((1024 * t + 1751) ^ 2) = 2 * cfLen (2048 * t + 3486) (1024 * t + 1751) := by
  have s0 := terminal (2) (by decide)
  have s1 := prepend_eq (3) (Nat.succ_pos 2) s0 (c := 7) (rfl)
  have s2 := prepend_eq (2) (Nat.succ_pos 1) s1 (c := 16) (rfl)
  have s3 := prepend_eq (64 * t + 108) (Nat.add_pos_right _ (Nat.succ_pos 107)) s2 (c := 1024 * t + 1735) (by ring)
  have s4 := prepend_eq (1) (Nat.succ_pos 0) s3 (c := 1024 * t + 1751) (by ring)
  have s5 := prepend_eq (1) (Nat.succ_pos 0) s4 (c := 2048 * t + 3486) (by ring)
  have q0 := terminal (3) (by decide)
  have q1 := prepend_eq (341) (Nat.succ_pos 340) q0 (c := 1024) (rfl)
  have q2 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q1 (c := 1024 * t + 1027) (by ring)
  have q3 := prepend_eq (1) (Nat.succ_pos 0) q2 (c := 1024 * t + 2051) (by ring)
  have q4 := prepend_eq (2) (Nat.succ_pos 1) q3 (c := 3072 * t + 5129) (by ring)
  have q5 := prepend_eq (2) (Nat.succ_pos 1) q4 (c := 7168 * t + 12309) (by ring)
  have q6 := prepend_eq (1) (Nat.succ_pos 0) q5 (c := 10240 * t + 17438) (by ring)
  have q7 := prepend_eq (2) (Nat.succ_pos 1) q6 (c := 27648 * t + 47185) (by ring)
  have q8 := prepend_eq (2) (Nat.succ_pos 1) q7 (c := 65536 * t + 111808) (by ring)
  have q9 := prepend_eq (16 * t + 26) (Nat.add_pos_right _ (Nat.succ_pos 25)) q8 (c := 1048576 * t ^ 2 + 3520512 * t + 2954193) (by ring)
  have q10 := prepend_eq (1) (Nat.succ_pos 0) q9 (c := (1024 * t + 1751) ^ 2) (by ring)
  have q11 := prepend_eq (3) (Nat.succ_pos 2) q10 (c := (2048 * t + 3486) ^ 2) (by ring)
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

lemma aff30_2048_1438_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 2048 = 1438) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h1438 : n = 1438
  · subst h1438; exact ⟨15, by decide, by decide, by decide, by have hs : cfLen 1438 15 = 4 := S 14 13 rfl (S 12 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))); have hq : cfLen 2067844 225 = 8 := S 224 94 rfl (S 93 37 rfl (S 36 20 rfl (S 19 17 rfl (S 16 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))); change cfLen 2067844 225 = 2 * cfLen 1438 15; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 2048 * t + 3486 := ⟨(n - 3486) / 2048, by omega⟩
  exact ⟨1024 * t + 1751, aff30_2048_1438 t⟩

lemma aff30_2048_1534 (t : ℕ) :
    1 ≤ (1024 * t + 1783) ∧ (1024 * t + 1783) ≤ (2048 * t + 3582) ∧ Nat.gcd (2048 * t + 3582) (1024 * t + 1783) = 1 ∧
    cfLen ((2048 * t + 3582) ^ 2) ((1024 * t + 1783) ^ 2) = 2 * cfLen (2048 * t + 3582) (1024 * t + 1783) := by
  have s0 := terminal (2) (by decide)
  have s1 := prepend_eq (3) (Nat.succ_pos 2) s0 (c := 7) (rfl)
  have s2 := prepend_eq (2) (Nat.succ_pos 1) s1 (c := 16) (rfl)
  have s3 := prepend_eq (64 * t + 111) (Nat.add_pos_right _ (Nat.succ_pos 110)) s2 (c := 1024 * t + 1783) (by ring)
  have s4 := prepend_eq (2) (Nat.succ_pos 1) s3 (c := 2048 * t + 3582) (by ring)
  have q0 := terminal (341) (by decide)
  have q1 := prepend_eq (2) (Nat.succ_pos 1) q0 (c := 683) (rfl)
  have q2 := prepend_eq (1) (Nat.succ_pos 0) q1 (c := 1024) (rfl)
  have q3 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q2 (c := 1024 * t + 1707) (by ring)
  have q4 := prepend_eq (12) (Nat.succ_pos 11) q3 (c := 12288 * t + 21508) (by ring)
  have q5 := prepend_eq (1) (Nat.succ_pos 0) q4 (c := 13312 * t + 23215) (by ring)
  have q6 := prepend_eq (3) (Nat.succ_pos 2) q5 (c := 52224 * t + 91153) (by ring)
  have q7 := prepend_eq (1) (Nat.succ_pos 0) q6 (c := 65536 * t + 114368) (by ring)
  have q8 := prepend_eq (16 * t + 27) (Nat.add_pos_right _ (Nat.succ_pos 26)) q7 (c := (1024 * t + 1783) ^ 2) (by ring)
  have q9 := prepend_eq (4) (Nat.succ_pos 3) q8 (c := (2048 * t + 3582) ^ 2) (by ring)
  exact ⟨by omega, by omega, s4.2.2.1, by rw [s4.2.2.2, q9.2.2.2]⟩

lemma aff30_2048_1534_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 2048 = 1534) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h1534 : n = 1534
  · subst h1534; exact ⟨3, by decide, by decide, by decide, by have hs : cfLen 1534 3 = 2 := S 2 1 rfl (S 0 0 rfl (Z 1)); have hq : cfLen 2353156 9 = 4 := S 8 7 rfl (S 6 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))); change cfLen 2353156 9 = 2 * cfLen 1534 3; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 2048 * t + 3582 := ⟨(n - 3582) / 2048, by omega⟩
  exact ⟨1024 * t + 1783, aff30_2048_1534 t⟩

lemma aff30_2048_1694 (t : ℕ) :
    1 ≤ (1024 * t + 1863) ∧ (1024 * t + 1863) ≤ (2048 * t + 3742) ∧ Nat.gcd (2048 * t + 3742) (1024 * t + 1863) = 1 ∧
    cfLen ((2048 * t + 3742) ^ 2) ((1024 * t + 1863) ^ 2) = 2 * cfLen (2048 * t + 3742) (1024 * t + 1863) := by
  have s0 := terminal (2) (by decide)
  have s1 := prepend_eq (3) (Nat.succ_pos 2) s0 (c := 7) (rfl)
  have s2 := prepend_eq (2) (Nat.succ_pos 1) s1 (c := 16) (rfl)
  have s3 := prepend_eq (64 * t + 116) (Nat.add_pos_right _ (Nat.succ_pos 115)) s2 (c := 1024 * t + 1863) (by ring)
  have s4 := prepend_eq (2) (Nat.succ_pos 1) s3 (c := 2048 * t + 3742) (by ring)
  have q0 := terminal (3) (by decide)
  have q1 := prepend_eq (2) (Nat.succ_pos 1) q0 (c := 7) (rfl)
  have q2 := prepend_eq (1) (Nat.succ_pos 0) q1 (c := 10) (rfl)
  have q3 := prepend_eq (50) (Nat.succ_pos 49) q2 (c := 507) (rfl)
  have q4 := prepend_eq (2) (Nat.succ_pos 1) q3 (c := 1024) (rfl)
  have q5 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q4 (c := 1024 * t + 1531) (by ring)
  have q6 := prepend_eq (3) (Nat.succ_pos 2) q5 (c := 3072 * t + 5617) (by ring)
  have q7 := prepend_eq (21) (Nat.succ_pos 20) q6 (c := 65536 * t + 119488) (by ring)
  have q8 := prepend_eq (16 * t + 29) (Nat.add_pos_right _ (Nat.succ_pos 28)) q7 (c := (1024 * t + 1863) ^ 2) (by ring)
  have q9 := prepend_eq (4) (Nat.succ_pos 3) q8 (c := (2048 * t + 3742) ^ 2) (by ring)
  exact ⟨by omega, by omega, s4.2.2.1, by rw [s4.2.2.2, q9.2.2.2]⟩

lemma aff30_2048_1694_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 2048 = 1694) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h1694 : n = 1694
  · subst h1694; exact ⟨13, by decide, by decide, by decide, by have hs : cfLen 1694 13 = 3 := S 12 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1))); have hq : cfLen 2869636 169 = 6 := S 168 16 rfl (S 15 9 rfl (S 8 7 rfl (S 6 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))); change cfLen 2869636 169 = 2 * cfLen 1694 13; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 2048 * t + 3742 := ⟨(n - 3742) / 2048, by omega⟩
  exact ⟨1024 * t + 1863, aff30_2048_1694 t⟩

lemma aff30_2048_1918 (t : ℕ) :
    1 ≤ (1024 * t + 1991) ∧ (1024 * t + 1991) ≤ (2048 * t + 3966) ∧ Nat.gcd (2048 * t + 3966) (1024 * t + 1991) = 1 ∧
    cfLen ((2048 * t + 3966) ^ 2) ((1024 * t + 1991) ^ 2) = 2 * cfLen (2048 * t + 3966) (1024 * t + 1991) := by
  have s0 := terminal (2) (by decide)
  have s1 := prepend_eq (3) (Nat.succ_pos 2) s0 (c := 7) (rfl)
  have s2 := prepend_eq (2) (Nat.succ_pos 1) s1 (c := 16) (rfl)
  have s3 := prepend_eq (64 * t + 123) (Nat.add_pos_right _ (Nat.succ_pos 122)) s2 (c := 1024 * t + 1975) (by ring)
  have s4 := prepend_eq (1) (Nat.succ_pos 0) s3 (c := 1024 * t + 1991) (by ring)
  have s5 := prepend_eq (1) (Nat.succ_pos 0) s4 (c := 2048 * t + 3966) (by ring)
  have q0 := terminal (5) (by decide)
  have q1 := prepend_eq (5) (Nat.succ_pos 4) q0 (c := 26) (rfl)
  have q2 := prepend_eq (19) (Nat.succ_pos 18) q1 (c := 499) (rfl)
  have q3 := prepend_eq (2) (Nat.succ_pos 1) q2 (c := 1024) (rfl)
  have q4 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q3 (c := 1024 * t + 1523) (by ring)
  have q5 := prepend_eq (2) (Nat.succ_pos 1) q4 (c := 2048 * t + 4070) (by ring)
  have q6 := prepend_eq (4) (Nat.succ_pos 3) q5 (c := 9216 * t + 17803) (by ring)
  have q7 := prepend_eq (1) (Nat.succ_pos 0) q6 (c := 11264 * t + 21873) (by ring)
  have q8 := prepend_eq (5) (Nat.succ_pos 4) q7 (c := 65536 * t + 127168) (by ring)
  have q9 := prepend_eq (16 * t + 30) (Nat.add_pos_right _ (Nat.succ_pos 29)) q8 (c := 1048576 * t ^ 2 + 4012032 * t + 3836913) (by ring)
  have q10 := prepend_eq (1) (Nat.succ_pos 0) q9 (c := (1024 * t + 1991) ^ 2) (by ring)
  have q11 := prepend_eq (3) (Nat.succ_pos 2) q10 (c := (2048 * t + 3966) ^ 2) (by ring)
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

lemma aff30_2048_1918_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 2048 = 1918) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h1918 : n = 1918
  · subst h1918; exact ⟨39, by decide, by decide, by decide, by have hs : cfLen 1918 39 = 5 := S 38 7 rfl (S 6 4 rfl (S 3 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1))))); have hq : cfLen 3678724 1521 = 10 := S 1520 946 rfl (S 945 575 rfl (S 574 371 rfl (S 370 204 rfl (S 203 167 rfl (S 166 37 rfl (S 36 19 rfl (S 18 18 rfl (S 17 1 rfl (S 0 0 rfl (Z 1)))))))))); change cfLen 3678724 1521 = 2 * cfLen 1918 39; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 2048 * t + 3966 := ⟨(n - 3966) / 2048, by omega⟩
  exact ⟨1024 * t + 1991, aff30_2048_1918 t⟩

lemma aff6_2048_38 (t : ℕ) :
    1 ≤ (1024 * t + 2075) ∧ (1024 * t + 2075) ≤ (2048 * t + 4134) ∧ Nat.gcd (2048 * t + 4134) (1024 * t + 2075) = 1 ∧
    cfLen ((2048 * t + 4134) ^ 2) ((1024 * t + 2075) ^ 2) = 2 * cfLen (2048 * t + 4134) (1024 * t + 2075) := by
  have s0 := terminal (5) (by decide)
  have s1 := prepend_eq (2) (Nat.succ_pos 1) s0 (c := 11) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 16) (rfl)
  have s3 := prepend_eq (64 * t + 128) (Nat.add_pos_right _ (Nat.succ_pos 127)) s2 (c := 1024 * t + 2059) (by ring)
  have s4 := prepend_eq (1) (Nat.succ_pos 0) s3 (c := 1024 * t + 2075) (by ring)
  have s5 := prepend_eq (1) (Nat.succ_pos 0) s4 (c := 2048 * t + 4134) (by ring)
  have q0 := terminal (14) (by decide)
  have q1 := prepend_eq (36) (Nat.succ_pos 35) q0 (c := 505) (rfl)
  have q2 := prepend_eq (1) (Nat.succ_pos 0) q1 (c := 519) (rfl)
  have q3 := prepend_eq (1) (Nat.succ_pos 0) q2 (c := 1024) (rfl)
  have q4 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q3 (c := 1024 * t + 1543) (by ring)
  have q5 := prepend_eq (1) (Nat.succ_pos 0) q4 (c := 1024 * t + 2567) (by ring)
  have q6 := prepend_eq (1) (Nat.succ_pos 0) q5 (c := 2048 * t + 4110) (by ring)
  have q7 := prepend_eq (15) (Nat.succ_pos 14) q6 (c := 31744 * t + 64217) (by ring)
  have q8 := prepend_eq (2) (Nat.succ_pos 1) q7 (c := 65536 * t + 132544) (by ring)
  have q9 := prepend_eq (16 * t + 31) (Nat.add_pos_right _ (Nat.succ_pos 30)) q8 (c := 1048576 * t ^ 2 + 4184064 * t + 4173081) (by ring)
  have q10 := prepend_eq (1) (Nat.succ_pos 0) q9 (c := (1024 * t + 2075) ^ 2) (by ring)
  have q11 := prepend_eq (3) (Nat.succ_pos 2) q10 (c := (2048 * t + 4134) ^ 2) (by ring)
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

lemma aff6_2048_38_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 2048 = 38) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h2086 : n = 2086
  · subst h2086; exact ⟨5, by decide, by decide, by decide, by have hs : cfLen 2086 5 = 2 := S 4 1 rfl (S 0 0 rfl (Z 1)); have hq : cfLen 4351396 25 = 4 := S 24 21 rfl (S 20 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1)))); change cfLen 4351396 25 = 2 * cfLen 2086 5; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 2048 * t + 4134 := ⟨(n - 4134) / 2048, by omega⟩
  exact ⟨1024 * t + 2075, aff6_2048_38 t⟩

lemma aff6_2048_166 (t : ℕ) :
    1 ≤ (1024 * t + 2123) ∧ (1024 * t + 2123) ≤ (2048 * t + 4262) ∧ Nat.gcd (2048 * t + 4262) (1024 * t + 2123) = 1 ∧
    cfLen ((2048 * t + 4262) ^ 2) ((1024 * t + 2123) ^ 2) = 2 * cfLen (2048 * t + 4262) (1024 * t + 2123) := by
  have s0 := terminal (5) (by decide)
  have s1 := prepend_eq (2) (Nat.succ_pos 1) s0 (c := 11) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 16) (rfl)
  have s3 := prepend_eq (64 * t + 132) (Nat.add_pos_right _ (Nat.succ_pos 131)) s2 (c := 1024 * t + 2123) (by ring)
  have s4 := prepend_eq (2) (Nat.succ_pos 1) s3 (c := 2048 * t + 4262) (by ring)
  have q0 := terminal (16) (by decide)
  have q1 := prepend_eq (3) (Nat.succ_pos 2) q0 (c := 49) (rfl)
  have q2 := prepend_eq (1) (Nat.succ_pos 0) q1 (c := 65) (rfl)
  have q3 := prepend_eq (14) (Nat.succ_pos 13) q2 (c := 959) (rfl)
  have q4 := prepend_eq (1) (Nat.succ_pos 0) q3 (c := 1024) (rfl)
  have q5 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q4 (c := 1024 * t + 1983) (by ring)
  have q6 := prepend_eq (7) (Nat.succ_pos 6) q5 (c := 7168 * t + 14905) (by ring)
  have q7 := prepend_eq (9) (Nat.succ_pos 8) q6 (c := 65536 * t + 136128) (by ring)
  have q8 := prepend_eq (16 * t + 33) (Nat.add_pos_right _ (Nat.succ_pos 32)) q7 (c := (1024 * t + 2123) ^ 2) (by ring)
  have q9 := prepend_eq (4) (Nat.succ_pos 3) q8 (c := (2048 * t + 4262) ^ 2) (by ring)
  exact ⟨by omega, by omega, s4.2.2.1, by rw [s4.2.2.2, q9.2.2.2]⟩

lemma aff6_2048_166_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 2048 = 166) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h166 : n = 166
  · subst h166; exact ⟨3, by decide, by decide, by decide, by have hs : cfLen 166 3 = 2 := S 2 1 rfl (S 0 0 rfl (Z 1)); have hq : cfLen 27556 9 = 4 := S 8 7 rfl (S 6 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))); change cfLen 27556 9 = 2 * cfLen 166 3; rw [hs, hq]⟩
  by_cases h2214 : n = 2214
  · subst h2214; exact ⟨7, by decide, by decide, by decide, by have hs : cfLen 2214 7 = 3 := S 6 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1))); have hq : cfLen 4901796 49 = 6 := S 48 32 rfl (S 31 17 rfl (S 16 15 rfl (S 14 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))); change cfLen 4901796 49 = 2 * cfLen 2214 7; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 2048 * t + 4262 := ⟨(n - 4262) / 2048, by omega⟩
  exact ⟨1024 * t + 2123, aff6_2048_166 t⟩

lemma aff6_2048_358 (t : ℕ) :
    1 ≤ (1024 * t + 1211) ∧ (1024 * t + 1211) ≤ (2048 * t + 2406) ∧ Nat.gcd (2048 * t + 2406) (1024 * t + 1211) = 1 ∧
    cfLen ((2048 * t + 2406) ^ 2) ((1024 * t + 1211) ^ 2) = 2 * cfLen (2048 * t + 2406) (1024 * t + 1211) := by
  have s0 := terminal (5) (by decide)
  have s1 := prepend_eq (2) (Nat.succ_pos 1) s0 (c := 11) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 16) (rfl)
  have s3 := prepend_eq (64 * t + 74) (Nat.add_pos_right _ (Nat.succ_pos 73)) s2 (c := 1024 * t + 1195) (by ring)
  have s4 := prepend_eq (1) (Nat.succ_pos 0) s3 (c := 1024 * t + 1211) (by ring)
  have s5 := prepend_eq (1) (Nat.succ_pos 0) s4 (c := 2048 * t + 2406) (by ring)
  have q0 := terminal (4) (by decide)
  have q1 := prepend_eq (2) (Nat.succ_pos 1) q0 (c := 9) (rfl)
  have q2 := prepend_eq (1) (Nat.succ_pos 0) q1 (c := 13) (rfl)
  have q3 := prepend_eq (1) (Nat.succ_pos 0) q2 (c := 22) (rfl)
  have q4 := prepend_eq (7) (Nat.succ_pos 6) q3 (c := 167) (rfl)
  have q5 := prepend_eq (6) (Nat.succ_pos 5) q4 (c := 1024) (rfl)
  have q6 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q5 (c := 1024 * t + 1191) (by ring)
  have q7 := prepend_eq (63) (Nat.succ_pos 62) q6 (c := 64512 * t + 76057) (by ring)
  have q8 := prepend_eq (1) (Nat.succ_pos 0) q7 (c := 65536 * t + 77248) (by ring)
  have q9 := prepend_eq (16 * t + 17) (Nat.add_pos_right _ (Nat.succ_pos 16)) q8 (c := 1048576 * t ^ 2 + 2414592 * t + 1389273) (by ring)
  have q10 := prepend_eq (1) (Nat.succ_pos 0) q9 (c := (1024 * t + 1211) ^ 2) (by ring)
  have q11 := prepend_eq (3) (Nat.succ_pos 2) q10 (c := (2048 * t + 2406) ^ 2) (by ring)
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

lemma aff6_2048_358_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 2048 = 358) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h358 : n = 358
  · subst h358; exact ⟨13, by decide, by decide, by decide, by have hs : cfLen 358 13 = 4 := S 12 7 rfl (S 6 6 rfl (S 5 1 rfl (S 0 0 rfl (Z 1)))); have hq : cfLen 128164 169 = 8 := S 168 62 rfl (S 61 45 rfl (S 44 17 rfl (S 16 11 rfl (S 10 6 rfl (S 5 5 rfl (S 4 1 rfl (S 0 0 rfl (Z 1)))))))); change cfLen 128164 169 = 2 * cfLen 358 13; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 2048 * t + 2406 := ⟨(n - 2406) / 2048, by omega⟩
  exact ⟨1024 * t + 1211, aff6_2048_358 t⟩

lemma aff6_2048_390 (t : ℕ) :
    1 ≤ (1024 * t + 2251) ∧ (1024 * t + 2251) ≤ (2048 * t + 4486) ∧ Nat.gcd (2048 * t + 4486) (1024 * t + 2251) = 1 ∧
    cfLen ((2048 * t + 4486) ^ 2) ((1024 * t + 2251) ^ 2) = 2 * cfLen (2048 * t + 4486) (1024 * t + 2251) := by
  have s0 := terminal (5) (by decide)
  have s1 := prepend_eq (2) (Nat.succ_pos 1) s0 (c := 11) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 16) (rfl)
  have s3 := prepend_eq (64 * t + 139) (Nat.add_pos_right _ (Nat.succ_pos 138)) s2 (c := 1024 * t + 2235) (by ring)
  have s4 := prepend_eq (1) (Nat.succ_pos 0) s3 (c := 1024 * t + 2251) (by ring)
  have s5 := prepend_eq (1) (Nat.succ_pos 0) s4 (c := 2048 * t + 4486) (by ring)
  have q0 := terminal (2) (by decide)
  have q1 := prepend_eq (36) (Nat.succ_pos 35) q0 (c := 73) (rfl)
  have q2 := prepend_eq (13) (Nat.succ_pos 12) q1 (c := 951) (rfl)
  have q3 := prepend_eq (1) (Nat.succ_pos 0) q2 (c := 1024) (rfl)
  have q4 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q3 (c := 1024 * t + 1975) (by ring)
  have q5 := prepend_eq (3) (Nat.succ_pos 2) q4 (c := 3072 * t + 6949) (by ring)
  have q6 := prepend_eq (1) (Nat.succ_pos 0) q5 (c := 4096 * t + 8924) (by ring)
  have q7 := prepend_eq (3) (Nat.succ_pos 2) q6 (c := 15360 * t + 33721) (by ring)
  have q8 := prepend_eq (4) (Nat.succ_pos 3) q7 (c := 65536 * t + 143808) (by ring)
  have q9 := prepend_eq (16 * t + 34) (Nat.add_pos_right _ (Nat.succ_pos 33)) q8 (c := 1048576 * t ^ 2 + 4544512 * t + 4923193) (by ring)
  have q10 := prepend_eq (1) (Nat.succ_pos 0) q9 (c := (1024 * t + 2251) ^ 2) (by ring)
  have q11 := prepend_eq (3) (Nat.succ_pos 2) q10 (c := (2048 * t + 4486) ^ 2) (by ring)
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

lemma aff6_2048_390_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 2048 = 390) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h390 : n = 390
  · subst h390; exact ⟨23, by decide, by decide, by decide, by have hs : cfLen 390 23 = 3 := S 22 22 rfl (S 21 1 rfl (S 0 0 rfl (Z 1))); have hq : cfLen 152100 529 = 6 := S 528 277 rfl (S 276 252 rfl (S 251 25 rfl (S 24 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))); change cfLen 152100 529 = 2 * cfLen 390 23; rw [hs, hq]⟩
  by_cases h2438 : n = 2438
  · subst h2438; exact ⟨9, by decide, by decide, by decide, by have hs : cfLen 2438 9 = 3 := S 8 8 rfl (S 7 1 rfl (S 0 0 rfl (Z 1))); have hq : cfLen 5943844 81 = 6 := S 80 64 rfl (S 63 17 rfl (S 16 13 rfl (S 12 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1)))))); change cfLen 5943844 81 = 2 * cfLen 2438 9; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 2048 * t + 4486 := ⟨(n - 4486) / 2048, by omega⟩
  exact ⟨1024 * t + 2251, aff6_2048_390 t⟩

lemma aff6_2048_486 (t : ℕ) :
    1 ≤ (1024 * t + 1275) ∧ (1024 * t + 1275) ≤ (2048 * t + 2534) ∧ Nat.gcd (2048 * t + 2534) (1024 * t + 1275) = 1 ∧
    cfLen ((2048 * t + 2534) ^ 2) ((1024 * t + 1275) ^ 2) = 2 * cfLen (2048 * t + 2534) (1024 * t + 1275) := by
  have s0 := terminal (5) (by decide)
  have s1 := prepend_eq (2) (Nat.succ_pos 1) s0 (c := 11) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 16) (rfl)
  have s3 := prepend_eq (64 * t + 78) (Nat.add_pos_right _ (Nat.succ_pos 77)) s2 (c := 1024 * t + 1259) (by ring)
  have s4 := prepend_eq (1) (Nat.succ_pos 0) s3 (c := 1024 * t + 1275) (by ring)
  have s5 := prepend_eq (1) (Nat.succ_pos 0) s4 (c := 2048 * t + 2534) (by ring)
  have q0 := terminal (3) (by decide)
  have q1 := prepend_eq (2) (Nat.succ_pos 1) q0 (c := 7) (rfl)
  have q2 := prepend_eq (4) (Nat.succ_pos 3) q1 (c := 31) (rfl)
  have q3 := prepend_eq (3) (Nat.succ_pos 2) q2 (c := 100) (rfl)
  have q4 := prepend_eq (2) (Nat.succ_pos 1) q3 (c := 231) (rfl)
  have q5 := prepend_eq (4) (Nat.succ_pos 3) q4 (c := 1024) (rfl)
  have q6 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q5 (c := 1024 * t + 1255) (by ring)
  have q7 := prepend_eq (63) (Nat.succ_pos 62) q6 (c := 64512 * t + 80089) (by ring)
  have q8 := prepend_eq (1) (Nat.succ_pos 0) q7 (c := 65536 * t + 81344) (by ring)
  have q9 := prepend_eq (16 * t + 18) (Nat.add_pos_right _ (Nat.succ_pos 17)) q8 (c := 1048576 * t ^ 2 + 2545664 * t + 1544281) (by ring)
  have q10 := prepend_eq (1) (Nat.succ_pos 0) q9 (c := (1024 * t + 1275) ^ 2) (by ring)
  have q11 := prepend_eq (3) (Nat.succ_pos 2) q10 (c := (2048 * t + 2534) ^ 2) (by ring)
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

lemma aff6_2048_486_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 2048 = 486) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h486 : n = 486
  · subst h486; exact ⟨5, by decide, by decide, by decide, by have hs : cfLen 486 5 = 2 := S 4 1 rfl (S 0 0 rfl (Z 1)); have hq : cfLen 236196 25 = 4 := S 24 21 rfl (S 20 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1)))); change cfLen 236196 25 = 2 * cfLen 486 5; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 2048 * t + 2534 := ⟨(n - 2534) / 2048, by omega⟩
  exact ⟨1024 * t + 1275, aff6_2048_486 t⟩

lemma aff6_2048_614 (t : ℕ) :
    1 ≤ (1024 * t + 1339) ∧ (1024 * t + 1339) ≤ (2048 * t + 2662) ∧ Nat.gcd (2048 * t + 2662) (1024 * t + 1339) = 1 ∧
    cfLen ((2048 * t + 2662) ^ 2) ((1024 * t + 1339) ^ 2) = 2 * cfLen (2048 * t + 2662) (1024 * t + 1339) := by
  have s0 := terminal (5) (by decide)
  have s1 := prepend_eq (2) (Nat.succ_pos 1) s0 (c := 11) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 16) (rfl)
  have s3 := prepend_eq (64 * t + 82) (Nat.add_pos_right _ (Nat.succ_pos 81)) s2 (c := 1024 * t + 1323) (by ring)
  have s4 := prepend_eq (1) (Nat.succ_pos 0) s3 (c := 1024 * t + 1339) (by ring)
  have s5 := prepend_eq (1) (Nat.succ_pos 0) s4 (c := 2048 * t + 2662) (by ring)
  have q0 := terminal (2) (by decide)
  have q1 := prepend_eq (1) (Nat.succ_pos 0) q0 (c := 3) (rfl)
  have q2 := prepend_eq (5) (Nat.succ_pos 4) q1 (c := 17) (rfl)
  have q3 := prepend_eq (8) (Nat.succ_pos 7) q2 (c := 139) (rfl)
  have q4 := prepend_eq (2) (Nat.succ_pos 1) q3 (c := 295) (rfl)
  have q5 := prepend_eq (3) (Nat.succ_pos 2) q4 (c := 1024) (rfl)
  have q6 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q5 (c := 1024 * t + 1319) (by ring)
  have q7 := prepend_eq (63) (Nat.succ_pos 62) q6 (c := 64512 * t + 84121) (by ring)
  have q8 := prepend_eq (1) (Nat.succ_pos 0) q7 (c := 65536 * t + 85440) (by ring)
  have q9 := prepend_eq (16 * t + 19) (Nat.add_pos_right _ (Nat.succ_pos 18)) q8 (c := 1048576 * t ^ 2 + 2676736 * t + 1707481) (by ring)
  have q10 := prepend_eq (1) (Nat.succ_pos 0) q9 (c := (1024 * t + 1339) ^ 2) (by ring)
  have q11 := prepend_eq (3) (Nat.succ_pos 2) q10 (c := (2048 * t + 2662) ^ 2) (by ring)
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

lemma aff6_2048_614_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 2048 = 614) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h614 : n = 614
  · subst h614; exact ⟨13, by decide, by decide, by decide, by have hs : cfLen 614 13 = 3 := S 12 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1))); have hq : cfLen 376996 169 = 6 := S 168 126 rfl (S 125 43 rfl (S 42 40 rfl (S 39 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))))); change cfLen 376996 169 = 2 * cfLen 614 13; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 2048 * t + 2662 := ⟨(n - 2662) / 2048, by omega⟩
  exact ⟨1024 * t + 1339, aff6_2048_614 t⟩

lemma aff6_2048_1542 (t : ℕ) :
    1 ≤ (1024 * t + 1803) ∧ (1024 * t + 1803) ≤ (2048 * t + 3590) ∧ Nat.gcd (2048 * t + 3590) (1024 * t + 1803) = 1 ∧
    cfLen ((2048 * t + 3590) ^ 2) ((1024 * t + 1803) ^ 2) = 2 * cfLen (2048 * t + 3590) (1024 * t + 1803) := by
  have s0 := terminal (5) (by decide)
  have s1 := prepend_eq (2) (Nat.succ_pos 1) s0 (c := 11) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 16) (rfl)
  have s3 := prepend_eq (64 * t + 111) (Nat.add_pos_right _ (Nat.succ_pos 110)) s2 (c := 1024 * t + 1787) (by ring)
  have s4 := prepend_eq (1) (Nat.succ_pos 0) s3 (c := 1024 * t + 1803) (by ring)
  have s5 := prepend_eq (1) (Nat.succ_pos 0) s4 (c := 2048 * t + 3590) (by ring)
  have q0 := terminal (17) (by decide)
  have q1 := prepend_eq (1) (Nat.succ_pos 0) q0 (c := 18) (rfl)
  have q2 := prepend_eq (27) (Nat.succ_pos 26) q1 (c := 503) (rfl)
  have q3 := prepend_eq (2) (Nat.succ_pos 1) q2 (c := 1024) (rfl)
  have q4 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q3 (c := 1024 * t + 1527) (by ring)
  have q5 := prepend_eq (3) (Nat.succ_pos 2) q4 (c := 3072 * t + 5605) (by ring)
  have q6 := prepend_eq (1) (Nat.succ_pos 0) q5 (c := 4096 * t + 7132) (by ring)
  have q7 := prepend_eq (3) (Nat.succ_pos 2) q6 (c := 15360 * t + 27001) (by ring)
  have q8 := prepend_eq (4) (Nat.succ_pos 3) q7 (c := 65536 * t + 115136) (by ring)
  have q9 := prepend_eq (16 * t + 27) (Nat.add_pos_right _ (Nat.succ_pos 26)) q8 (c := 1048576 * t ^ 2 + 3627008 * t + 3135673) (by ring)
  have q10 := prepend_eq (1) (Nat.succ_pos 0) q9 (c := (1024 * t + 1803) ^ 2) (by ring)
  have q11 := prepend_eq (3) (Nat.succ_pos 2) q10 (c := (2048 * t + 3590) ^ 2) (by ring)
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

lemma aff6_2048_1542_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 2048 = 1542) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h1542 : n = 1542
  · subst h1542; exact ⟨5, by decide, by decide, by decide, by have hs : cfLen 1542 5 = 3 := S 4 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1))); have hq : cfLen 2377764 25 = 6 := S 24 14 rfl (S 13 11 rfl (S 10 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))); change cfLen 2377764 25 = 2 * cfLen 1542 5; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 2048 * t + 3590 := ⟨(n - 3590) / 2048, by omega⟩
  exact ⟨1024 * t + 1803, aff6_2048_1542 t⟩

lemma aff6_2048_1830 (t : ℕ) :
    1 ≤ (1024 * t + 1931) ∧ (1024 * t + 1931) ≤ (2048 * t + 3878) ∧ Nat.gcd (2048 * t + 3878) (1024 * t + 1931) = 1 ∧
    cfLen ((2048 * t + 3878) ^ 2) ((1024 * t + 1931) ^ 2) = 2 * cfLen (2048 * t + 3878) (1024 * t + 1931) := by
  have s0 := terminal (5) (by decide)
  have s1 := prepend_eq (2) (Nat.succ_pos 1) s0 (c := 11) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 16) (rfl)
  have s3 := prepend_eq (64 * t + 120) (Nat.add_pos_right _ (Nat.succ_pos 119)) s2 (c := 1024 * t + 1931) (by ring)
  have s4 := prepend_eq (2) (Nat.succ_pos 1) s3 (c := 2048 * t + 3878) (by ring)
  have q0 := terminal (4) (by decide)
  have q1 := prepend_eq (63) (Nat.succ_pos 62) q0 (c := 253) (rfl)
  have q2 := prepend_eq (1) (Nat.succ_pos 0) q1 (c := 257) (rfl)
  have q3 := prepend_eq (2) (Nat.succ_pos 1) q2 (c := 767) (rfl)
  have q4 := prepend_eq (1) (Nat.succ_pos 0) q3 (c := 1024) (rfl)
  have q5 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q4 (c := 1024 * t + 1791) (by ring)
  have q6 := prepend_eq (7) (Nat.succ_pos 6) q5 (c := 7168 * t + 13561) (by ring)
  have q7 := prepend_eq (9) (Nat.succ_pos 8) q6 (c := 65536 * t + 123840) (by ring)
  have q8 := prepend_eq (16 * t + 30) (Nat.add_pos_right _ (Nat.succ_pos 29)) q7 (c := (1024 * t + 1931) ^ 2) (by ring)
  have q9 := prepend_eq (4) (Nat.succ_pos 3) q8 (c := (2048 * t + 3878) ^ 2) (by ring)
  exact ⟨by omega, by omega, s4.2.2.1, by rw [s4.2.2.2, q9.2.2.2]⟩

lemma aff6_2048_1830_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 2048 = 1830) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h1830 : n = 1830
  · subst h1830; exact ⟨23, by decide, by decide, by decide, by have hs : cfLen 1830 23 = 5 := S 22 13 rfl (S 12 10 rfl (S 9 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1))))); have hq : cfLen 3348900 529 = 10 := S 528 330 rfl (S 329 199 rfl (S 198 131 rfl (S 130 68 rfl (S 67 63 rfl (S 62 5 rfl (S 4 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))))); change cfLen 3348900 529 = 2 * cfLen 1830 23; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 2048 * t + 3878 := ⟨(n - 3878) / 2048, by omega⟩
  exact ⟨1024 * t + 1931, aff6_2048_1830 t⟩

lemma aff6_2048_1958 (t : ℕ) :
    1 ≤ (1024 * t + 2011) ∧ (1024 * t + 2011) ≤ (2048 * t + 4006) ∧ Nat.gcd (2048 * t + 4006) (1024 * t + 2011) = 1 ∧
    cfLen ((2048 * t + 4006) ^ 2) ((1024 * t + 2011) ^ 2) = 2 * cfLen (2048 * t + 4006) (1024 * t + 2011) := by
  have s0 := terminal (5) (by decide)
  have s1 := prepend_eq (2) (Nat.succ_pos 1) s0 (c := 11) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 16) (rfl)
  have s3 := prepend_eq (64 * t + 124) (Nat.add_pos_right _ (Nat.succ_pos 123)) s2 (c := 1024 * t + 1995) (by ring)
  have s4 := prepend_eq (1) (Nat.succ_pos 0) s3 (c := 1024 * t + 2011) (by ring)
  have s5 := prepend_eq (1) (Nat.succ_pos 0) s4 (c := 2048 * t + 4006) (by ring)
  have q0 := terminal (113) (by decide)
  have q1 := prepend_eq (1) (Nat.succ_pos 0) q0 (c := 114) (rfl)
  have q2 := prepend_eq (3) (Nat.succ_pos 2) q1 (c := 455) (rfl)
  have q3 := prepend_eq (2) (Nat.succ_pos 1) q2 (c := 1024) (rfl)
  have q4 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q3 (c := 1024 * t + 1479) (by ring)
  have q5 := prepend_eq (1) (Nat.succ_pos 0) q4 (c := 1024 * t + 2503) (by ring)
  have q6 := prepend_eq (1) (Nat.succ_pos 0) q5 (c := 2048 * t + 3982) (by ring)
  have q7 := prepend_eq (15) (Nat.succ_pos 14) q6 (c := 31744 * t + 62233) (by ring)
  have q8 := prepend_eq (2) (Nat.succ_pos 1) q7 (c := 65536 * t + 128448) (by ring)
  have q9 := prepend_eq (16 * t + 30) (Nat.add_pos_right _ (Nat.succ_pos 29)) q8 (c := 1048576 * t ^ 2 + 4052992 * t + 3915673) (by ring)
  have q10 := prepend_eq (1) (Nat.succ_pos 0) q9 (c := (1024 * t + 2011) ^ 2) (by ring)
  have q11 := prepend_eq (3) (Nat.succ_pos 2) q10 (c := (2048 * t + 4006) ^ 2) (by ring)
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

lemma aff6_2048_1958_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 2048 = 1958) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h1958 : n = 1958
  · subst h1958; exact ⟨9, by decide, by decide, by decide, by have hs : cfLen 1958 9 = 4 := S 8 5 rfl (S 4 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1)))); have hq : cfLen 3833764 81 = 8 := S 80 34 rfl (S 33 13 rfl (S 12 8 rfl (S 7 5 rfl (S 4 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))); change cfLen 3833764 81 = 2 * cfLen 1958 9; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 2048 * t + 4006 := ⟨(n - 4006) / 2048, by omega⟩
  exact ⟨1024 * t + 2011, aff6_2048_1958 t⟩

lemma aff6_16384_646 (t : ℕ) :
    1 ≤ (8192 * t + 16691) ∧ (8192 * t + 16691) ≤ (16384 * t + 33414) ∧ Nat.gcd (16384 * t + 33414) (8192 * t + 16691) = 1 ∧
    cfLen ((16384 * t + 33414) ^ 2) ((8192 * t + 16691) ^ 2) = 2 * cfLen (16384 * t + 33414) (8192 * t + 16691) := by
  have s0 := terminal (6) (by decide)
  have s1 := prepend_eq (2) (Nat.succ_pos 1) s0 (c := 13) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 19) (rfl)
  have s3 := prepend_eq (1) (Nat.succ_pos 0) s2 (c := 32) (rfl)
  have s4 := prepend_eq (256 * t + 521) (Nat.add_pos_right _ (Nat.succ_pos 520)) s3 (c := 8192 * t + 16691) (by ring)
  have s5 := prepend_eq (2) (Nat.succ_pos 1) s4 (c := 16384 * t + 33414) (by ring)
  have q0 := terminal (26) (by decide)
  have q1 := prepend_eq (1) (Nat.succ_pos 0) q0 (c := 27) (rfl)
  have q2 := prepend_eq (2) (Nat.succ_pos 1) q1 (c := 80) (rfl)
  have q3 := prepend_eq (6) (Nat.succ_pos 5) q2 (c := 507) (rfl)
  have q4 := prepend_eq (16) (Nat.succ_pos 15) q3 (c := 8192) (rfl)
  have q5 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q4 (c := 8192 * t + 8699) (by ring)
  have q6 := prepend_eq (1) (Nat.succ_pos 0) q5 (c := 8192 * t + 16891) (by ring)
  have q7 := prepend_eq (41) (Nat.succ_pos 40) q6 (c := 344064 * t + 701230) (by ring)
  have q8 := prepend_eq (1) (Nat.succ_pos 0) q7 (c := 352256 * t + 718121) (by ring)
  have q9 := prepend_eq (2) (Nat.succ_pos 1) q8 (c := 1048576 * t + 2137472) (by ring)
  have q10 := prepend_eq (64 * t + 130) (Nat.add_pos_right _ (Nat.succ_pos 129)) q9 (c := (8192 * t + 16691) ^ 2) (by ring)
  have q11 := prepend_eq (4) (Nat.succ_pos 3) q10 (c := (16384 * t + 33414) ^ 2) (by ring)
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

lemma aff6_16384_646_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 16384 = 646) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h646 : n = 646
  · subst h646; exact ⟨7, by decide, by decide, by decide, by have hs : cfLen 646 7 = 3 := S 6 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1))); have hq : cfLen 417316 49 = 6 := S 48 32 rfl (S 31 17 rfl (S 16 15 rfl (S 14 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))); change cfLen 417316 49 = 2 * cfLen 646 7; rw [hs, hq]⟩
  by_cases h17030 : n = 17030
  · subst h17030; exact ⟨21, by decide, by decide, by decide, by have hs : cfLen 17030 21 = 3 := S 20 20 rfl (S 19 1 rfl (S 0 0 rfl (Z 1))); have hq : cfLen 290020900 441 = 6 := S 440 337 rfl (S 336 104 rfl (S 103 25 rfl (S 24 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1)))))); change cfLen 290020900 441 = 2 * cfLen 17030 21; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 16384 * t + 33414 := ⟨(n - 33414) / 16384, by omega⟩
  exact ⟨8192 * t + 16691, aff6_16384_646 t⟩

lemma aff6_16384_838 (t : ℕ) :
    1 ≤ (8192 * t + 16819) ∧ (8192 * t + 16819) ≤ (16384 * t + 33606) ∧ Nat.gcd (16384 * t + 33606) (8192 * t + 16819) = 1 ∧
    cfLen ((16384 * t + 33606) ^ 2) ((8192 * t + 16819) ^ 2) = 2 * cfLen (16384 * t + 33606) (8192 * t + 16819) := by
  have s0 := terminal (6) (by decide)
  have s1 := prepend_eq (2) (Nat.succ_pos 1) s0 (c := 13) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 19) (rfl)
  have s3 := prepend_eq (1) (Nat.succ_pos 0) s2 (c := 32) (rfl)
  have s4 := prepend_eq (256 * t + 524) (Nat.add_pos_right _ (Nat.succ_pos 523)) s3 (c := 8192 * t + 16787) (by ring)
  have s5 := prepend_eq (1) (Nat.succ_pos 0) s4 (c := 8192 * t + 16819) (by ring)
  have s6 := prepend_eq (1) (Nat.succ_pos 0) s5 (c := 16384 * t + 33606) (by ring)
  have q0 := terminal (18) (by decide)
  have q1 := prepend_eq (2) (Nat.succ_pos 1) q0 (c := 37) (rfl)
  have q2 := prepend_eq (2) (Nat.succ_pos 1) q1 (c := 92) (rfl)
  have q3 := prepend_eq (4) (Nat.succ_pos 3) q2 (c := 405) (rfl)
  have q4 := prepend_eq (19) (Nat.succ_pos 18) q3 (c := 7787) (rfl)
  have q5 := prepend_eq (1) (Nat.succ_pos 0) q4 (c := 8192) (rfl)
  have q6 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q5 (c := 8192 * t + 15979) (by ring)
  have q7 := prepend_eq (9) (Nat.succ_pos 8) q6 (c := 73728 * t + 152003) (by ring)
  have q8 := prepend_eq (1) (Nat.succ_pos 0) q7 (c := 81920 * t + 167982) (by ring)
  have q9 := prepend_eq (5) (Nat.succ_pos 4) q8 (c := 483328 * t + 991913) (by ring)
  have q10 := prepend_eq (2) (Nat.succ_pos 1) q9 (c := 1048576 * t + 2151808) (by ring)
  have q11 := prepend_eq (64 * t + 130) (Nat.add_pos_right _ (Nat.succ_pos 129)) q10 (c := 67108864 * t ^ 2 + 274513920 * t + 280726953) (by ring)
  have q12 := prepend_eq (1) (Nat.succ_pos 0) q11 (c := (8192 * t + 16819) ^ 2) (by ring)
  have q13 := prepend_eq (3) (Nat.succ_pos 2) q12 (c := (16384 * t + 33606) ^ 2) (by ring)
  exact ⟨by omega, by omega, s6.2.2.1, by rw [s6.2.2.2, q13.2.2.2]⟩

lemma aff6_16384_838_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 16384 = 838) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h838 : n = 838
  · subst h838; exact ⟨13, by decide, by decide, by decide, by have hs : cfLen 838 13 = 3 := S 12 6 rfl (S 5 1 rfl (S 0 0 rfl (Z 1))); have hq : cfLen 702244 169 = 6 := S 168 49 rfl (S 48 22 rfl (S 21 5 rfl (S 4 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))); change cfLen 702244 169 = 2 * cfLen 838 13; rw [hs, hq]⟩
  by_cases h17222 : n = 17222
  · subst h17222; exact ⟨29, by decide, by decide, by decide, by have hs : cfLen 17222 29 = 4 := S 28 25 rfl (S 24 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1)))); have hq : cfLen 296597284 841 = 8 := S 840 132 rfl (S 131 49 rfl (S 48 34 rfl (S 33 15 rfl (S 14 4 rfl (S 3 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))))))); change cfLen 296597284 841 = 2 * cfLen 17222 29; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 16384 * t + 33606 := ⟨(n - 33606) / 16384, by omega⟩
  exact ⟨8192 * t + 16819, aff6_16384_838 t⟩

lemma aff6_16384_1350 (t : ℕ) :
    1 ≤ (8192 * t + 17075) ∧ (8192 * t + 17075) ≤ (16384 * t + 34118) ∧ Nat.gcd (16384 * t + 34118) (8192 * t + 17075) = 1 ∧
    cfLen ((16384 * t + 34118) ^ 2) ((8192 * t + 17075) ^ 2) = 2 * cfLen (16384 * t + 34118) (8192 * t + 17075) := by
  have s0 := terminal (6) (by decide)
  have s1 := prepend_eq (2) (Nat.succ_pos 1) s0 (c := 13) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 19) (rfl)
  have s3 := prepend_eq (1) (Nat.succ_pos 0) s2 (c := 32) (rfl)
  have s4 := prepend_eq (256 * t + 532) (Nat.add_pos_right _ (Nat.succ_pos 531)) s3 (c := 8192 * t + 17043) (by ring)
  have s5 := prepend_eq (1) (Nat.succ_pos 0) s4 (c := 8192 * t + 17075) (by ring)
  have s6 := prepend_eq (1) (Nat.succ_pos 0) s5 (c := 16384 * t + 34118) (by ring)
  have q0 := terminal (2) (by decide)
  have q1 := prepend_eq (1) (Nat.succ_pos 0) q0 (c := 3) (rfl)
  have q2 := prepend_eq (48) (Nat.succ_pos 47) q1 (c := 146) (rfl)
  have q3 := prepend_eq (1) (Nat.succ_pos 0) q2 (c := 149) (rfl)
  have q4 := prepend_eq (53) (Nat.succ_pos 52) q3 (c := 8043) (rfl)
  have q5 := prepend_eq (1) (Nat.succ_pos 0) q4 (c := 8192) (rfl)
  have q6 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q5 (c := 8192 * t + 16235) (by ring)
  have q7 := prepend_eq (9) (Nat.succ_pos 8) q6 (c := 73728 * t + 154307) (by ring)
  have q8 := prepend_eq (1) (Nat.succ_pos 0) q7 (c := 81920 * t + 170542) (by ring)
  have q9 := prepend_eq (5) (Nat.succ_pos 4) q8 (c := 483328 * t + 1007017) (by ring)
  have q10 := prepend_eq (2) (Nat.succ_pos 1) q9 (c := 1048576 * t + 2184576) (by ring)
  have q11 := prepend_eq (64 * t + 132) (Nat.add_pos_right _ (Nat.succ_pos 131)) q10 (c := 67108864 * t ^ 2 + 278708224 * t + 289371049) (by ring)
  have q12 := prepend_eq (1) (Nat.succ_pos 0) q11 (c := (8192 * t + 17075) ^ 2) (by ring)
  have q13 := prepend_eq (3) (Nat.succ_pos 2) q12 (c := (16384 * t + 34118) ^ 2) (by ring)
  exact ⟨by omega, by omega, s6.2.2.1, by rw [s6.2.2.2, q13.2.2.2]⟩

lemma aff6_16384_1350_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 16384 = 1350) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h1350 : n = 1350
  · subst h1350; exact ⟨17, by decide, by decide, by decide, by have hs : cfLen 1350 17 = 4 := S 16 7 rfl (S 6 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))); have hq : cfLen 1822500 289 = 8 := S 288 66 rfl (S 65 25 rfl (S 24 16 rfl (S 15 9 rfl (S 8 7 rfl (S 6 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))); change cfLen 1822500 289 = 2 * cfLen 1350 17; rw [hs, hq]⟩
  by_cases h17734 : n = 17734
  · subst h17734; exact ⟨3, by decide, by decide, by decide, by have hs : cfLen 17734 3 = 2 := S 2 1 rfl (S 0 0 rfl (Z 1)); have hq : cfLen 314494756 9 = 4 := S 8 7 rfl (S 6 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))); change cfLen 314494756 9 = 2 * cfLen 17734 3; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 16384 * t + 34118 := ⟨(n - 34118) / 16384, by omega⟩
  exact ⟨8192 * t + 17075, aff6_16384_1350 t⟩

lemma aff6_16384_1670 (t : ℕ) :
    1 ≤ (8192 * t + 17203) ∧ (8192 * t + 17203) ≤ (16384 * t + 34438) ∧ Nat.gcd (16384 * t + 34438) (8192 * t + 17203) = 1 ∧
    cfLen ((16384 * t + 34438) ^ 2) ((8192 * t + 17203) ^ 2) = 2 * cfLen (16384 * t + 34438) (8192 * t + 17203) := by
  have s0 := terminal (6) (by decide)
  have s1 := prepend_eq (2) (Nat.succ_pos 1) s0 (c := 13) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 19) (rfl)
  have s3 := prepend_eq (1) (Nat.succ_pos 0) s2 (c := 32) (rfl)
  have s4 := prepend_eq (256 * t + 537) (Nat.add_pos_right _ (Nat.succ_pos 536)) s3 (c := 8192 * t + 17203) (by ring)
  have s5 := prepend_eq (2) (Nat.succ_pos 1) s4 (c := 16384 * t + 34438) (by ring)
  have q0 := terminal (2) (by decide)
  have q1 := prepend_eq (9) (Nat.succ_pos 8) q0 (c := 19) (rfl)
  have q2 := prepend_eq (2) (Nat.succ_pos 1) q1 (c := 40) (rfl)
  have q3 := prepend_eq (25) (Nat.succ_pos 24) q2 (c := 1019) (rfl)
  have q4 := prepend_eq (8) (Nat.succ_pos 7) q3 (c := 8192) (rfl)
  have q5 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q4 (c := 8192 * t + 9211) (by ring)
  have q6 := prepend_eq (1) (Nat.succ_pos 0) q5 (c := 8192 * t + 17403) (by ring)
  have q7 := prepend_eq (41) (Nat.succ_pos 40) q6 (c := 344064 * t + 722734) (by ring)
  have q8 := prepend_eq (1) (Nat.succ_pos 0) q7 (c := 352256 * t + 740137) (by ring)
  have q9 := prepend_eq (2) (Nat.succ_pos 1) q8 (c := 1048576 * t + 2203008) (by ring)
  have q10 := prepend_eq (64 * t + 134) (Nat.add_pos_right _ (Nat.succ_pos 133)) q9 (c := (8192 * t + 17203) ^ 2) (by ring)
  have q11 := prepend_eq (4) (Nat.succ_pos 3) q10 (c := (16384 * t + 34438) ^ 2) (by ring)
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

lemma aff6_16384_1670_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 16384 = 1670) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h1670 : n = 1670
  · subst h1670; exact ⟨53, by decide, by decide, by decide, by have hs : cfLen 1670 53 = 4 := S 52 27 rfl (S 26 26 rfl (S 25 1 rfl (S 0 0 rfl (Z 1)))); have hq : cfLen 2788900 2809 = 8 := S 2808 2372 rfl (S 2371 437 rfl (S 436 187 rfl (S 186 63 rfl (S 62 61 rfl (S 60 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))); change cfLen 2788900 2809 = 2 * cfLen 1670 53; rw [hs, hq]⟩
  by_cases h18054 : n = 18054
  · subst h18054; exact ⟨5, by decide, by decide, by decide, by have hs : cfLen 18054 5 = 3 := S 4 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1))); have hq : cfLen 325946916 25 = 6 := S 24 16 rfl (S 15 9 rfl (S 8 7 rfl (S 6 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))); change cfLen 325946916 25 = 2 * cfLen 18054 5; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 16384 * t + 34438 := ⟨(n - 34438) / 16384, by omega⟩
  exact ⟨8192 * t + 17203, aff6_16384_1670 t⟩

lemma aff6_16384_2630 (t : ℕ) :
    1 ≤ (8192 * t + 9523) ∧ (8192 * t + 9523) ≤ (16384 * t + 19014) ∧ Nat.gcd (16384 * t + 19014) (8192 * t + 9523) = 1 ∧
    cfLen ((16384 * t + 19014) ^ 2) ((8192 * t + 9523) ^ 2) = 2 * cfLen (16384 * t + 19014) (8192 * t + 9523) := by
  have s0 := terminal (6) (by decide)
  have s1 := prepend_eq (2) (Nat.succ_pos 1) s0 (c := 13) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 19) (rfl)
  have s3 := prepend_eq (1) (Nat.succ_pos 0) s2 (c := 32) (rfl)
  have s4 := prepend_eq (256 * t + 296) (Nat.add_pos_right _ (Nat.succ_pos 295)) s3 (c := 8192 * t + 9491) (by ring)
  have s5 := prepend_eq (1) (Nat.succ_pos 0) s4 (c := 8192 * t + 9523) (by ring)
  have s6 := prepend_eq (1) (Nat.succ_pos 0) s5 (c := 16384 * t + 19014) (by ring)
  have q0 := terminal (25) (by decide)
  have q1 := prepend_eq (1) (Nat.succ_pos 0) q0 (c := 26) (rfl)
  have q2 := prepend_eq (5) (Nat.succ_pos 4) q1 (c := 155) (rfl)
  have q3 := prepend_eq (2) (Nat.succ_pos 1) q2 (c := 336) (rfl)
  have q4 := prepend_eq (1) (Nat.succ_pos 0) q3 (c := 491) (rfl)
  have q5 := prepend_eq (16) (Nat.succ_pos 15) q4 (c := 8192) (rfl)
  have q6 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q5 (c := 8192 * t + 8683) (by ring)
  have q7 := prepend_eq (9) (Nat.succ_pos 8) q6 (c := 73728 * t + 86339) (by ring)
  have q8 := prepend_eq (1) (Nat.succ_pos 0) q7 (c := 81920 * t + 95022) (by ring)
  have q9 := prepend_eq (5) (Nat.succ_pos 4) q8 (c := 483328 * t + 561449) (by ring)
  have q10 := prepend_eq (2) (Nat.succ_pos 1) q9 (c := 1048576 * t + 1217920) (by ring)
  have q11 := prepend_eq (64 * t + 73) (Nat.add_pos_right _ (Nat.succ_pos 72)) q10 (c := 67108864 * t ^ 2 + 154976256 * t + 89469609) (by ring)
  have q12 := prepend_eq (1) (Nat.succ_pos 0) q11 (c := (8192 * t + 9523) ^ 2) (by ring)
  have q13 := prepend_eq (3) (Nat.succ_pos 2) q12 (c := (16384 * t + 19014) ^ 2) (by ring)
  exact ⟨by omega, by omega, s6.2.2.1, by rw [s6.2.2.2, q13.2.2.2]⟩

lemma aff6_16384_2630_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 16384 = 2630) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h2630 : n = 2630
  · subst h2630; exact ⟨33, by decide, by decide, by decide, by have hs : cfLen 2630 33 = 5 := S 32 23 rfl (S 22 10 rfl (S 9 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1))))); have hq : cfLen 6916900 1089 = 10 := S 1088 661 rfl (S 660 428 rfl (S 427 233 rfl (S 232 195 rfl (S 194 38 rfl (S 37 5 rfl (S 4 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))))); change cfLen 6916900 1089 = 2 * cfLen 2630 33; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 16384 * t + 19014 := ⟨(n - 19014) / 16384, by omega⟩
  exact ⟨8192 * t + 9523, aff6_16384_2630 t⟩

lemma aff6_16384_3142 (t : ℕ) :
    1 ≤ (8192 * t + 9779) ∧ (8192 * t + 9779) ≤ (16384 * t + 19526) ∧ Nat.gcd (16384 * t + 19526) (8192 * t + 9779) = 1 ∧
    cfLen ((16384 * t + 19526) ^ 2) ((8192 * t + 9779) ^ 2) = 2 * cfLen (16384 * t + 19526) (8192 * t + 9779) := by
  have s0 := terminal (6) (by decide)
  have s1 := prepend_eq (2) (Nat.succ_pos 1) s0 (c := 13) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 19) (rfl)
  have s3 := prepend_eq (1) (Nat.succ_pos 0) s2 (c := 32) (rfl)
  have s4 := prepend_eq (256 * t + 304) (Nat.add_pos_right _ (Nat.succ_pos 303)) s3 (c := 8192 * t + 9747) (by ring)
  have s5 := prepend_eq (1) (Nat.succ_pos 0) s4 (c := 8192 * t + 9779) (by ring)
  have s6 := prepend_eq (1) (Nat.succ_pos 0) s5 (c := 16384 * t + 19526) (by ring)
  have q0 := terminal (3) (by decide)
  have q1 := prepend_eq (7) (Nat.succ_pos 6) q0 (c := 22) (rfl)
  have q2 := prepend_eq (1) (Nat.succ_pos 0) q1 (c := 25) (rfl)
  have q3 := prepend_eq (28) (Nat.succ_pos 27) q2 (c := 722) (rfl)
  have q4 := prepend_eq (1) (Nat.succ_pos 0) q3 (c := 747) (rfl)
  have q5 := prepend_eq (10) (Nat.succ_pos 9) q4 (c := 8192) (rfl)
  have q6 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q5 (c := 8192 * t + 8939) (by ring)
  have q7 := prepend_eq (9) (Nat.succ_pos 8) q6 (c := 73728 * t + 88643) (by ring)
  have q8 := prepend_eq (1) (Nat.succ_pos 0) q7 (c := 81920 * t + 97582) (by ring)
  have q9 := prepend_eq (5) (Nat.succ_pos 4) q8 (c := 483328 * t + 576553) (by ring)
  have q10 := prepend_eq (2) (Nat.succ_pos 1) q9 (c := 1048576 * t + 1250688) (by ring)
  have q11 := prepend_eq (64 * t + 75) (Nat.add_pos_right _ (Nat.succ_pos 74)) q10 (c := 67108864 * t ^ 2 + 159170560 * t + 94378153) (by ring)
  have q12 := prepend_eq (1) (Nat.succ_pos 0) q11 (c := (8192 * t + 9779) ^ 2) (by ring)
  have q13 := prepend_eq (3) (Nat.succ_pos 2) q12 (c := (16384 * t + 19526) ^ 2) (by ring)
  exact ⟨by omega, by omega, s6.2.2.1, by rw [s6.2.2.2, q13.2.2.2]⟩

lemma aff6_16384_3142_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 16384 = 3142) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h3142 : n = 3142
  · subst h3142; exact ⟨5, by decide, by decide, by decide, by have hs : cfLen 3142 5 = 3 := S 4 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1))); have hq : cfLen 9872164 25 = 6 := S 24 14 rfl (S 13 11 rfl (S 10 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))); change cfLen 9872164 25 = 2 * cfLen 3142 5; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 16384 * t + 19526 := ⟨(n - 19526) / 16384, by omega⟩
  exact ⟨8192 * t + 9779, aff6_16384_3142 t⟩

lemma aff6_16384_3718 (t : ℕ) :
    1 ≤ (8192 * t + 18227) ∧ (8192 * t + 18227) ≤ (16384 * t + 36486) ∧ Nat.gcd (16384 * t + 36486) (8192 * t + 18227) = 1 ∧
    cfLen ((16384 * t + 36486) ^ 2) ((8192 * t + 18227) ^ 2) = 2 * cfLen (16384 * t + 36486) (8192 * t + 18227) := by
  have s0 := terminal (6) (by decide)
  have s1 := prepend_eq (2) (Nat.succ_pos 1) s0 (c := 13) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 19) (rfl)
  have s3 := prepend_eq (1) (Nat.succ_pos 0) s2 (c := 32) (rfl)
  have s4 := prepend_eq (256 * t + 569) (Nat.add_pos_right _ (Nat.succ_pos 568)) s3 (c := 8192 * t + 18227) (by ring)
  have s5 := prepend_eq (2) (Nat.succ_pos 1) s4 (c := 16384 * t + 36486) (by ring)
  have q0 := terminal (2) (by decide)
  have q1 := prepend_eq (1) (Nat.succ_pos 0) q0 (c := 3) (rfl)
  have q2 := prepend_eq (6) (Nat.succ_pos 5) q1 (c := 20) (rfl)
  have q3 := prepend_eq (102) (Nat.succ_pos 101) q2 (c := 2043) (rfl)
  have q4 := prepend_eq (4) (Nat.succ_pos 3) q3 (c := 8192) (rfl)
  have q5 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q4 (c := 8192 * t + 10235) (by ring)
  have q6 := prepend_eq (1) (Nat.succ_pos 0) q5 (c := 8192 * t + 18427) (by ring)
  have q7 := prepend_eq (41) (Nat.succ_pos 40) q6 (c := 344064 * t + 765742) (by ring)
  have q8 := prepend_eq (1) (Nat.succ_pos 0) q7 (c := 352256 * t + 784169) (by ring)
  have q9 := prepend_eq (2) (Nat.succ_pos 1) q8 (c := 1048576 * t + 2334080) (by ring)
  have q10 := prepend_eq (64 * t + 142) (Nat.add_pos_right _ (Nat.succ_pos 141)) q9 (c := (8192 * t + 18227) ^ 2) (by ring)
  have q11 := prepend_eq (4) (Nat.succ_pos 3) q10 (c := (16384 * t + 36486) ^ 2) (by ring)
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

lemma aff6_16384_3718_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 16384 = 3718) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h3718 : n = 3718
  · subst h3718; exact ⟨49, by decide, by decide, by decide, by have hs : cfLen 3718 49 = 4 := S 48 43 rfl (S 42 6 rfl (S 5 1 rfl (S 0 0 rfl (Z 1)))); have hq : cfLen 13823524 2401 = 8 := S 2400 967 rfl (S 966 467 rfl (S 466 33 rfl (S 32 5 rfl (S 4 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))); change cfLen 13823524 2401 = 2 * cfLen 3718 49; rw [hs, hq]⟩
  by_cases h20102 : n = 20102
  · subst h20102; exact ⟨9, by decide, by decide, by decide, by have hs : cfLen 20102 9 = 4 := S 8 5 rfl (S 4 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1)))); have hq : cfLen 404090404 81 = 8 := S 80 34 rfl (S 33 13 rfl (S 12 8 rfl (S 7 5 rfl (S 4 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))); change cfLen 404090404 81 = 2 * cfLen 20102 9; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 16384 * t + 36486 := ⟨(n - 36486) / 16384, by omega⟩
  exact ⟨8192 * t + 18227, aff6_16384_3718 t⟩

lemma aff6_16384_4422 (t : ℕ) :
    1 ≤ (8192 * t + 10419) ∧ (8192 * t + 10419) ≤ (16384 * t + 20806) ∧ Nat.gcd (16384 * t + 20806) (8192 * t + 10419) = 1 ∧
    cfLen ((16384 * t + 20806) ^ 2) ((8192 * t + 10419) ^ 2) = 2 * cfLen (16384 * t + 20806) (8192 * t + 10419) := by
  have s0 := terminal (6) (by decide)
  have s1 := prepend_eq (2) (Nat.succ_pos 1) s0 (c := 13) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 19) (rfl)
  have s3 := prepend_eq (1) (Nat.succ_pos 0) s2 (c := 32) (rfl)
  have s4 := prepend_eq (256 * t + 324) (Nat.add_pos_right _ (Nat.succ_pos 323)) s3 (c := 8192 * t + 10387) (by ring)
  have s5 := prepend_eq (1) (Nat.succ_pos 0) s4 (c := 8192 * t + 10419) (by ring)
  have s6 := prepend_eq (1) (Nat.succ_pos 0) s5 (c := 16384 * t + 20806) (by ring)
  have q0 := terminal (43) (by decide)
  have q1 := prepend_eq (2) (Nat.succ_pos 1) q0 (c := 87) (rfl)
  have q2 := prepend_eq (1) (Nat.succ_pos 0) q1 (c := 130) (rfl)
  have q3 := prepend_eq (9) (Nat.succ_pos 8) q2 (c := 1257) (rfl)
  have q4 := prepend_eq (1) (Nat.succ_pos 0) q3 (c := 1387) (rfl)
  have q5 := prepend_eq (5) (Nat.succ_pos 4) q4 (c := 8192) (rfl)
  have q6 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q5 (c := 8192 * t + 9579) (by ring)
  have q7 := prepend_eq (9) (Nat.succ_pos 8) q6 (c := 73728 * t + 94403) (by ring)
  have q8 := prepend_eq (1) (Nat.succ_pos 0) q7 (c := 81920 * t + 103982) (by ring)
  have q9 := prepend_eq (5) (Nat.succ_pos 4) q8 (c := 483328 * t + 614313) (by ring)
  have q10 := prepend_eq (2) (Nat.succ_pos 1) q9 (c := 1048576 * t + 1332608) (by ring)
  have q11 := prepend_eq (64 * t + 80) (Nat.add_pos_right _ (Nat.succ_pos 79)) q10 (c := 67108864 * t ^ 2 + 169656320 * t + 107222953) (by ring)
  have q12 := prepend_eq (1) (Nat.succ_pos 0) q11 (c := (8192 * t + 10419) ^ 2) (by ring)
  have q13 := prepend_eq (3) (Nat.succ_pos 2) q12 (c := (16384 * t + 20806) ^ 2) (by ring)
  exact ⟨by omega, by omega, s6.2.2.1, by rw [s6.2.2.2, q13.2.2.2]⟩

lemma aff6_16384_4422_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 16384 = 4422) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h4422 : n = 4422
  · subst h4422; exact ⟨25, by decide, by decide, by decide, by have hs : cfLen 4422 25 = 4 := S 24 22 rfl (S 21 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))); have hq : cfLen 19554084 625 = 8 := S 624 334 rfl (S 333 291 rfl (S 290 43 rfl (S 42 33 rfl (S 32 10 rfl (S 9 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))))))); change cfLen 19554084 625 = 2 * cfLen 4422 25; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 16384 * t + 20806 := ⟨(n - 20806) / 16384, by omega⟩
  exact ⟨8192 * t + 10419, aff6_16384_4422 t⟩

lemma aff6_16384_4678 (t : ℕ) :
    1 ≤ (8192 * t + 10547) ∧ (8192 * t + 10547) ≤ (16384 * t + 21062) ∧ Nat.gcd (16384 * t + 21062) (8192 * t + 10547) = 1 ∧
    cfLen ((16384 * t + 21062) ^ 2) ((8192 * t + 10547) ^ 2) = 2 * cfLen (16384 * t + 21062) (8192 * t + 10547) := by
  have s0 := terminal (6) (by decide)
  have s1 := prepend_eq (2) (Nat.succ_pos 1) s0 (c := 13) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 19) (rfl)
  have s3 := prepend_eq (1) (Nat.succ_pos 0) s2 (c := 32) (rfl)
  have s4 := prepend_eq (256 * t + 328) (Nat.add_pos_right _ (Nat.succ_pos 327)) s3 (c := 8192 * t + 10515) (by ring)
  have s5 := prepend_eq (1) (Nat.succ_pos 0) s4 (c := 8192 * t + 10547) (by ring)
  have s6 := prepend_eq (1) (Nat.succ_pos 0) s5 (c := 16384 * t + 21062) (by ring)
  have q0 := terminal (6) (by decide)
  have q1 := prepend_eq (9) (Nat.succ_pos 8) q0 (c := 55) (rfl)
  have q2 := prepend_eq (5) (Nat.succ_pos 4) q1 (c := 281) (rfl)
  have q3 := prepend_eq (2) (Nat.succ_pos 1) q2 (c := 617) (rfl)
  have q4 := prepend_eq (2) (Nat.succ_pos 1) q3 (c := 1515) (rfl)
  have q5 := prepend_eq (5) (Nat.succ_pos 4) q4 (c := 8192) (rfl)
  have q6 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q5 (c := 8192 * t + 9707) (by ring)
  have q7 := prepend_eq (9) (Nat.succ_pos 8) q6 (c := 73728 * t + 95555) (by ring)
  have q8 := prepend_eq (1) (Nat.succ_pos 0) q7 (c := 81920 * t + 105262) (by ring)
  have q9 := prepend_eq (5) (Nat.succ_pos 4) q8 (c := 483328 * t + 621865) (by ring)
  have q10 := prepend_eq (2) (Nat.succ_pos 1) q9 (c := 1048576 * t + 1348992) (by ring)
  have q11 := prepend_eq (64 * t + 81) (Nat.add_pos_right _ (Nat.succ_pos 80)) q10 (c := 67108864 * t ^ 2 + 171753472 * t + 109890217) (by ring)
  have q12 := prepend_eq (1) (Nat.succ_pos 0) q11 (c := (8192 * t + 10547) ^ 2) (by ring)
  have q13 := prepend_eq (3) (Nat.succ_pos 2) q12 (c := (16384 * t + 21062) ^ 2) (by ring)
  exact ⟨by omega, by omega, s6.2.2.1, by rw [s6.2.2.2, q13.2.2.2]⟩

lemma aff6_16384_4678_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 16384 = 4678) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h4678 : n = 4678
  · subst h4678; exact ⟨93, by decide, by decide, by decide, by have hs : cfLen 4678 93 = 4 := S 92 28 rfl (S 27 9 rfl (S 8 1 rfl (S 0 0 rfl (Z 1)))); have hq : cfLen 21883684 8649 = 8 := S 8648 1714 rfl (S 1713 79 rfl (S 78 55 rfl (S 54 24 rfl (S 23 7 rfl (S 6 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))))))); change cfLen 21883684 8649 = 2 * cfLen 4678 93; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 16384 * t + 21062 := ⟨(n - 21062) / 16384, by omega⟩
  exact ⟨8192 * t + 10547, aff6_16384_4678 t⟩

lemma aff6_16384_4934 (t : ℕ) :
    1 ≤ (8192 * t + 10675) ∧ (8192 * t + 10675) ≤ (16384 * t + 21318) ∧ Nat.gcd (16384 * t + 21318) (8192 * t + 10675) = 1 ∧
    cfLen ((16384 * t + 21318) ^ 2) ((8192 * t + 10675) ^ 2) = 2 * cfLen (16384 * t + 21318) (8192 * t + 10675) := by
  have s0 := terminal (6) (by decide)
  have s1 := prepend_eq (2) (Nat.succ_pos 1) s0 (c := 13) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 19) (rfl)
  have s3 := prepend_eq (1) (Nat.succ_pos 0) s2 (c := 32) (rfl)
  have s4 := prepend_eq (256 * t + 332) (Nat.add_pos_right _ (Nat.succ_pos 331)) s3 (c := 8192 * t + 10643) (by ring)
  have s5 := prepend_eq (1) (Nat.succ_pos 0) s4 (c := 8192 * t + 10675) (by ring)
  have s6 := prepend_eq (1) (Nat.succ_pos 0) s5 (c := 16384 * t + 21318) (by ring)
  have q0 := terminal (3) (by decide)
  have q1 := prepend_eq (3) (Nat.succ_pos 2) q0 (c := 10) (rfl)
  have q2 := prepend_eq (2) (Nat.succ_pos 1) q1 (c := 23) (rfl)
  have q3 := prepend_eq (70) (Nat.succ_pos 69) q2 (c := 1620) (rfl)
  have q4 := prepend_eq (1) (Nat.succ_pos 0) q3 (c := 1643) (rfl)
  have q5 := prepend_eq (4) (Nat.succ_pos 3) q4 (c := 8192) (rfl)
  have q6 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q5 (c := 8192 * t + 9835) (by ring)
  have q7 := prepend_eq (9) (Nat.succ_pos 8) q6 (c := 73728 * t + 96707) (by ring)
  have q8 := prepend_eq (1) (Nat.succ_pos 0) q7 (c := 81920 * t + 106542) (by ring)
  have q9 := prepend_eq (5) (Nat.succ_pos 4) q8 (c := 483328 * t + 629417) (by ring)
  have q10 := prepend_eq (2) (Nat.succ_pos 1) q9 (c := 1048576 * t + 1365376) (by ring)
  have q11 := prepend_eq (64 * t + 82) (Nat.add_pos_right _ (Nat.succ_pos 81)) q10 (c := 67108864 * t ^ 2 + 173850624 * t + 112590249) (by ring)
  have q12 := prepend_eq (1) (Nat.succ_pos 0) q11 (c := (8192 * t + 10675) ^ 2) (by ring)
  have q13 := prepend_eq (3) (Nat.succ_pos 2) q12 (c := (16384 * t + 21318) ^ 2) (by ring)
  exact ⟨by omega, by omega, s6.2.2.1, by rw [s6.2.2.2, q13.2.2.2]⟩

lemma aff6_16384_4934_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 16384 = 4934) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h4934 : n = 4934
  · subst h4934; exact ⟨7, by decide, by decide, by decide, by have hs : cfLen 4934 7 = 3 := S 6 6 rfl (S 5 1 rfl (S 0 0 rfl (Z 1))); have hq : cfLen 24344356 49 = 6 := S 48 29 rfl (S 28 20 rfl (S 19 9 rfl (S 8 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))); change cfLen 24344356 49 = 2 * cfLen 4934 7; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 16384 * t + 21318 := ⟨(n - 21318) / 16384, by omega⟩
  exact ⟨8192 * t + 10675, aff6_16384_4934 t⟩

lemma aff6_16384_5510 (t : ℕ) :
    1 ≤ (8192 * t + 19155) ∧ (8192 * t + 19155) ≤ (16384 * t + 38278) ∧ Nat.gcd (16384 * t + 38278) (8192 * t + 19155) = 1 ∧
    cfLen ((16384 * t + 38278) ^ 2) ((8192 * t + 19155) ^ 2) = 2 * cfLen (16384 * t + 38278) (8192 * t + 19155) := by
  have s0 := terminal (6) (by decide)
  have s1 := prepend_eq (2) (Nat.succ_pos 1) s0 (c := 13) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 19) (rfl)
  have s3 := prepend_eq (1) (Nat.succ_pos 0) s2 (c := 32) (rfl)
  have s4 := prepend_eq (256 * t + 597) (Nat.add_pos_right _ (Nat.succ_pos 596)) s3 (c := 8192 * t + 19123) (by ring)
  have s5 := prepend_eq (1) (Nat.succ_pos 0) s4 (c := 8192 * t + 19155) (by ring)
  have s6 := prepend_eq (1) (Nat.succ_pos 0) s5 (c := 16384 * t + 38278) (by ring)
  have q0 := terminal (2) (by decide)
  have q1 := prepend_eq (58) (Nat.succ_pos 57) q0 (c := 117) (rfl)
  have q2 := prepend_eq (69) (Nat.succ_pos 68) q1 (c := 8075) (rfl)
  have q3 := prepend_eq (1) (Nat.succ_pos 0) q2 (c := 8192) (rfl)
  have q4 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q3 (c := 8192 * t + 16267) (by ring)
  have q5 := prepend_eq (2) (Nat.succ_pos 1) q4 (c := 16384 * t + 40726) (by ring)
  have q6 := prepend_eq (1) (Nat.succ_pos 0) q5 (c := 24576 * t + 56993) (by ring)
  have q7 := prepend_eq (5) (Nat.succ_pos 4) q6 (c := 139264 * t + 325691) (by ring)
  have q8 := prepend_eq (2) (Nat.succ_pos 1) q7 (c := 303104 * t + 708375) (by ring)
  have q9 := prepend_eq (2) (Nat.succ_pos 1) q8 (c := 745472 * t + 1742441) (by ring)
  have q10 := prepend_eq (1) (Nat.succ_pos 0) q9 (c := 1048576 * t + 2450816) (by ring)
  have q11 := prepend_eq (64 * t + 148) (Nat.add_pos_right _ (Nat.succ_pos 147)) q10 (c := 67108864 * t ^ 2 + 312786944 * t + 364463209) (by ring)
  have q12 := prepend_eq (1) (Nat.succ_pos 0) q11 (c := (8192 * t + 19155) ^ 2) (by ring)
  have q13 := prepend_eq (3) (Nat.succ_pos 2) q12 (c := (16384 * t + 38278) ^ 2) (by ring)
  exact ⟨by omega, by omega, s6.2.2.1, by rw [s6.2.2.2, q13.2.2.2]⟩

lemma aff6_16384_5510_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 16384 = 5510) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h5510 : n = 5510
  · subst h5510; exact ⟨7, by decide, by decide, by decide, by have hs : cfLen 5510 7 = 2 := S 6 1 rfl (S 0 0 rfl (Z 1)); have hq : cfLen 30360100 49 = 4 := S 48 43 rfl (S 42 6 rfl (S 5 1 rfl (S 0 0 rfl (Z 1)))); change cfLen 30360100 49 = 2 * cfLen 5510 7; rw [hs, hq]⟩
  by_cases h21894 : n = 21894
  · subst h21894; exact ⟨19, by decide, by decide, by decide, by have hs : cfLen 21894 19 = 3 := S 18 6 rfl (S 5 1 rfl (S 0 0 rfl (Z 1))); have hq : cfLen 479347236 361 = 6 := S 360 245 rfl (S 244 116 rfl (S 115 13 rfl (S 12 12 rfl (S 11 1 rfl (S 0 0 rfl (Z 1)))))); change cfLen 479347236 361 = 2 * cfLen 21894 19; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 16384 * t + 38278 := ⟨(n - 38278) / 16384, by omega⟩
  exact ⟨8192 * t + 19155, aff6_16384_5510 t⟩

lemma aff6_16384_6214 (t : ℕ) :
    1 ≤ (8192 * t + 11315) ∧ (8192 * t + 11315) ≤ (16384 * t + 22598) ∧ Nat.gcd (16384 * t + 22598) (8192 * t + 11315) = 1 ∧
    cfLen ((16384 * t + 22598) ^ 2) ((8192 * t + 11315) ^ 2) = 2 * cfLen (16384 * t + 22598) (8192 * t + 11315) := by
  have s0 := terminal (6) (by decide)
  have s1 := prepend_eq (2) (Nat.succ_pos 1) s0 (c := 13) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 19) (rfl)
  have s3 := prepend_eq (1) (Nat.succ_pos 0) s2 (c := 32) (rfl)
  have s4 := prepend_eq (256 * t + 352) (Nat.add_pos_right _ (Nat.succ_pos 351)) s3 (c := 8192 * t + 11283) (by ring)
  have s5 := prepend_eq (1) (Nat.succ_pos 0) s4 (c := 8192 * t + 11315) (by ring)
  have s6 := prepend_eq (1) (Nat.succ_pos 0) s5 (c := 16384 * t + 22598) (by ring)
  have q0 := terminal (134) (by decide)
  have q1 := prepend_eq (3) (Nat.succ_pos 2) q0 (c := 403) (rfl)
  have q2 := prepend_eq (2) (Nat.succ_pos 1) q1 (c := 940) (rfl)
  have q3 := prepend_eq (1) (Nat.succ_pos 0) q2 (c := 1343) (rfl)
  have q4 := prepend_eq (1) (Nat.succ_pos 0) q3 (c := 2283) (rfl)
  have q5 := prepend_eq (3) (Nat.succ_pos 2) q4 (c := 8192) (rfl)
  have q6 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q5 (c := 8192 * t + 10475) (by ring)
  have q7 := prepend_eq (9) (Nat.succ_pos 8) q6 (c := 73728 * t + 102467) (by ring)
  have q8 := prepend_eq (1) (Nat.succ_pos 0) q7 (c := 81920 * t + 112942) (by ring)
  have q9 := prepend_eq (5) (Nat.succ_pos 4) q8 (c := 483328 * t + 667177) (by ring)
  have q10 := prepend_eq (2) (Nat.succ_pos 1) q9 (c := 1048576 * t + 1447296) (by ring)
  have q11 := prepend_eq (64 * t + 87) (Nat.add_pos_right _ (Nat.succ_pos 86)) q10 (c := 67108864 * t ^ 2 + 184336384 * t + 126581929) (by ring)
  have q12 := prepend_eq (1) (Nat.succ_pos 0) q11 (c := (8192 * t + 11315) ^ 2) (by ring)
  have q13 := prepend_eq (3) (Nat.succ_pos 2) q12 (c := (16384 * t + 22598) ^ 2) (by ring)
  exact ⟨by omega, by omega, s6.2.2.1, by rw [s6.2.2.2, q13.2.2.2]⟩

lemma aff6_16384_6214_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 16384 = 6214) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h6214 : n = 6214
  · subst h6214; exact ⟨3, by decide, by decide, by decide, by have hs : cfLen 6214 3 = 2 := S 2 1 rfl (S 0 0 rfl (Z 1)); have hq : cfLen 38613796 9 = 4 := S 8 7 rfl (S 6 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))); change cfLen 38613796 9 = 2 * cfLen 6214 3; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 16384 * t + 22598 := ⟨(n - 22598) / 16384, by omega⟩
  exact ⟨8192 * t + 11315, aff6_16384_6214 t⟩

lemma aff6_16384_6982 (t : ℕ) :
    1 ≤ (8192 * t + 11699) ∧ (8192 * t + 11699) ≤ (16384 * t + 23366) ∧ Nat.gcd (16384 * t + 23366) (8192 * t + 11699) = 1 ∧
    cfLen ((16384 * t + 23366) ^ 2) ((8192 * t + 11699) ^ 2) = 2 * cfLen (16384 * t + 23366) (8192 * t + 11699) := by
  have s0 := terminal (6) (by decide)
  have s1 := prepend_eq (2) (Nat.succ_pos 1) s0 (c := 13) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 19) (rfl)
  have s3 := prepend_eq (1) (Nat.succ_pos 0) s2 (c := 32) (rfl)
  have s4 := prepend_eq (256 * t + 364) (Nat.add_pos_right _ (Nat.succ_pos 363)) s3 (c := 8192 * t + 11667) (by ring)
  have s5 := prepend_eq (1) (Nat.succ_pos 0) s4 (c := 8192 * t + 11699) (by ring)
  have s6 := prepend_eq (1) (Nat.succ_pos 0) s5 (c := 16384 * t + 23366) (by ring)
  have q0 := terminal (2) (by decide)
  have q1 := prepend_eq (3) (Nat.succ_pos 2) q0 (c := 7) (rfl)
  have q2 := prepend_eq (26) (Nat.succ_pos 25) q1 (c := 184) (rfl)
  have q3 := prepend_eq (1) (Nat.succ_pos 0) q2 (c := 191) (rfl)
  have q4 := prepend_eq (13) (Nat.succ_pos 12) q3 (c := 2667) (rfl)
  have q5 := prepend_eq (3) (Nat.succ_pos 2) q4 (c := 8192) (rfl)
  have q6 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q5 (c := 8192 * t + 10859) (by ring)
  have q7 := prepend_eq (9) (Nat.succ_pos 8) q6 (c := 73728 * t + 105923) (by ring)
  have q8 := prepend_eq (1) (Nat.succ_pos 0) q7 (c := 81920 * t + 116782) (by ring)
  have q9 := prepend_eq (5) (Nat.succ_pos 4) q8 (c := 483328 * t + 689833) (by ring)
  have q10 := prepend_eq (2) (Nat.succ_pos 1) q9 (c := 1048576 * t + 1496448) (by ring)
  have q11 := prepend_eq (64 * t + 90) (Nat.add_pos_right _ (Nat.succ_pos 89)) q10 (c := 67108864 * t ^ 2 + 190627840 * t + 135370153) (by ring)
  have q12 := prepend_eq (1) (Nat.succ_pos 0) q11 (c := (8192 * t + 11699) ^ 2) (by ring)
  have q13 := prepend_eq (3) (Nat.succ_pos 2) q12 (c := (16384 * t + 23366) ^ 2) (by ring)
  exact ⟨by omega, by omega, s6.2.2.1, by rw [s6.2.2.2, q13.2.2.2]⟩

lemma aff6_16384_6982_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 16384 = 6982) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h6982 : n = 6982
  · subst h6982; exact ⟨19, by decide, by decide, by decide, by have hs : cfLen 6982 19 = 3 := S 18 9 rfl (S 8 1 rfl (S 0 0 rfl (Z 1))); have hq : cfLen 48748324 361 = 6 := S 360 328 rfl (S 327 33 rfl (S 32 31 rfl (S 30 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))); change cfLen 48748324 361 = 2 * cfLen 6982 19; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 16384 * t + 23366 := ⟨(n - 23366) / 16384, by omega⟩
  exact ⟨8192 * t + 11699, aff6_16384_6982 t⟩

lemma aff6_16384_7110 (t : ℕ) :
    1 ≤ (8192 * t + 19955) ∧ (8192 * t + 19955) ≤ (16384 * t + 39878) ∧ Nat.gcd (16384 * t + 39878) (8192 * t + 19955) = 1 ∧
    cfLen ((16384 * t + 39878) ^ 2) ((8192 * t + 19955) ^ 2) = 2 * cfLen (16384 * t + 39878) (8192 * t + 19955) := by
  have s0 := terminal (6) (by decide)
  have s1 := prepend_eq (2) (Nat.succ_pos 1) s0 (c := 13) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 19) (rfl)
  have s3 := prepend_eq (1) (Nat.succ_pos 0) s2 (c := 32) (rfl)
  have s4 := prepend_eq (256 * t + 622) (Nat.add_pos_right _ (Nat.succ_pos 621)) s3 (c := 8192 * t + 19923) (by ring)
  have s5 := prepend_eq (1) (Nat.succ_pos 0) s4 (c := 8192 * t + 19955) (by ring)
  have s6 := prepend_eq (1) (Nat.succ_pos 0) s5 (c := 16384 * t + 39878) (by ring)
  have q0 := terminal (2) (by decide)
  have q1 := prepend_eq (682) (Nat.succ_pos 681) q0 (c := 1365) (rfl)
  have q2 := prepend_eq (5) (Nat.succ_pos 4) q1 (c := 6827) (rfl)
  have q3 := prepend_eq (1) (Nat.succ_pos 0) q2 (c := 8192) (rfl)
  have q4 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q3 (c := 8192 * t + 15019) (by ring)
  have q5 := prepend_eq (1) (Nat.succ_pos 0) q4 (c := 8192 * t + 23211) (by ring)
  have q6 := prepend_eq (1) (Nat.succ_pos 0) q5 (c := 16384 * t + 38230) (by ring)
  have q7 := prepend_eq (1) (Nat.succ_pos 0) q6 (c := 24576 * t + 61441) (by ring)
  have q8 := prepend_eq (1) (Nat.succ_pos 0) q7 (c := 40960 * t + 99671) (by ring)
  have q9 := prepend_eq (24) (Nat.succ_pos 23) q8 (c := 1007616 * t + 2453545) (by ring)
  have q10 := prepend_eq (1) (Nat.succ_pos 0) q9 (c := 1048576 * t + 2553216) (by ring)
  have q11 := prepend_eq (64 * t + 154) (Nat.add_pos_right _ (Nat.succ_pos 153)) q10 (c := 67108864 * t ^ 2 + 325894144 * t + 395648809) (by ring)
  have q12 := prepend_eq (1) (Nat.succ_pos 0) q11 (c := (8192 * t + 19955) ^ 2) (by ring)
  have q13 := prepend_eq (3) (Nat.succ_pos 2) q12 (c := (16384 * t + 39878) ^ 2) (by ring)
  exact ⟨by omega, by omega, s6.2.2.1, by rw [s6.2.2.2, q13.2.2.2]⟩

lemma aff6_16384_7110_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 16384 = 7110) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h7110 : n = 7110
  · subst h7110; exact ⟨13, by decide, by decide, by decide, by have hs : cfLen 7110 13 = 3 := S 12 12 rfl (S 11 1 rfl (S 0 0 rfl (Z 1))); have hq : cfLen 50552100 169 = 6 := S 168 144 rfl (S 143 25 rfl (S 24 19 rfl (S 18 6 rfl (S 5 1 rfl (S 0 0 rfl (Z 1)))))); change cfLen 50552100 169 = 2 * cfLen 7110 13; rw [hs, hq]⟩
  by_cases h23494 : n = 23494
  · subst h23494; exact ⟨3, by decide, by decide, by decide, by have hs : cfLen 23494 3 = 2 := S 2 1 rfl (S 0 0 rfl (Z 1)); have hq : cfLen 551968036 9 = 4 := S 8 7 rfl (S 6 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))); change cfLen 551968036 9 = 2 * cfLen 23494 3; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 16384 * t + 39878 := ⟨(n - 39878) / 16384, by omega⟩
  exact ⟨8192 * t + 19955, aff6_16384_7110 t⟩

lemma aff6_16384_7846 (t : ℕ) :
    1 ≤ (8192 * t + 12131) ∧ (8192 * t + 12131) ≤ (16384 * t + 24230) ∧ Nat.gcd (16384 * t + 24230) (8192 * t + 12131) = 1 ∧
    cfLen ((16384 * t + 24230) ^ 2) ((8192 * t + 12131) ^ 2) = 2 * cfLen (16384 * t + 24230) (8192 * t + 12131) := by
  have s0 := terminal (2) (by decide)
  have s1 := prepend_eq (1) (Nat.succ_pos 0) s0 (c := 3) (rfl)
  have s2 := prepend_eq (10) (Nat.succ_pos 9) s1 (c := 32) (rfl)
  have s3 := prepend_eq (256 * t + 378) (Nat.add_pos_right _ (Nat.succ_pos 377)) s2 (c := 8192 * t + 12099) (by ring)
  have s4 := prepend_eq (1) (Nat.succ_pos 0) s3 (c := 8192 * t + 12131) (by ring)
  have s5 := prepend_eq (1) (Nat.succ_pos 0) s4 (c := 16384 * t + 24230) (by ring)
  have q0 := terminal (5) (by decide)
  have q1 := prepend_eq (2) (Nat.succ_pos 1) q0 (c := 11) (rfl)
  have q2 := prepend_eq (2) (Nat.succ_pos 1) q1 (c := 27) (rfl)
  have q3 := prepend_eq (303) (Nat.succ_pos 302) q2 (c := 8192) (rfl)
  have q4 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q3 (c := 8192 * t + 8219) (by ring)
  have q5 := prepend_eq (2) (Nat.succ_pos 1) q4 (c := 16384 * t + 24630) (by ring)
  have q6 := prepend_eq (10) (Nat.succ_pos 9) q5 (c := 172032 * t + 254519) (by ring)
  have q7 := prepend_eq (5) (Nat.succ_pos 4) q6 (c := 876544 * t + 1297225) (by ring)
  have q8 := prepend_eq (1) (Nat.succ_pos 0) q7 (c := 1048576 * t + 1551744) (by ring)
  have q9 := prepend_eq (64 * t + 93) (Nat.add_pos_right _ (Nat.succ_pos 92)) q8 (c := 67108864 * t ^ 2 + 197705728 * t + 145609417) (by ring)
  have q10 := prepend_eq (1) (Nat.succ_pos 0) q9 (c := (8192 * t + 12131) ^ 2) (by ring)
  have q11 := prepend_eq (3) (Nat.succ_pos 2) q10 (c := (16384 * t + 24230) ^ 2) (by ring)
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

lemma aff6_16384_7846_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 16384 = 7846) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h7846 : n = 7846
  · subst h7846; exact ⟨7, by decide, by decide, by decide, by have hs : cfLen 7846 7 = 3 := S 6 6 rfl (S 5 1 rfl (S 0 0 rfl (Z 1))); have hq : cfLen 61559716 49 = 6 := S 48 36 rfl (S 35 13 rfl (S 12 10 rfl (S 9 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))))); change cfLen 61559716 49 = 2 * cfLen 7846 7; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 16384 * t + 24230 := ⟨(n - 24230) / 16384, by omega⟩
  exact ⟨8192 * t + 12131, aff6_16384_7846 t⟩

lemma aff6_16384_8198 (t : ℕ) :
    1 ≤ (8192 * t + 12275) ∧ (8192 * t + 12275) ≤ (16384 * t + 24582) ∧ Nat.gcd (16384 * t + 24582) (8192 * t + 12275) = 1 ∧
    cfLen ((16384 * t + 24582) ^ 2) ((8192 * t + 12275) ^ 2) = 2 * cfLen (16384 * t + 24582) (8192 * t + 12275) := by
  have s0 := terminal (6) (by decide)
  have s1 := prepend_eq (2) (Nat.succ_pos 1) s0 (c := 13) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 19) (rfl)
  have s3 := prepend_eq (1) (Nat.succ_pos 0) s2 (c := 32) (rfl)
  have s4 := prepend_eq (256 * t + 383) (Nat.add_pos_right _ (Nat.succ_pos 382)) s3 (c := 8192 * t + 12275) (by ring)
  have s5 := prepend_eq (2) (Nat.succ_pos 1) s4 (c := 16384 * t + 24582) (by ring)
  have q0 := terminal (7) (by decide)
  have q1 := prepend_eq (5) (Nat.succ_pos 4) q0 (c := 36) (rfl)
  have q2 := prepend_eq (4) (Nat.succ_pos 3) q1 (c := 151) (rfl)
  have q3 := prepend_eq (1) (Nat.succ_pos 0) q2 (c := 187) (rfl)
  have q4 := prepend_eq (43) (Nat.succ_pos 42) q3 (c := 8192) (rfl)
  have q5 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q4 (c := 8192 * t + 8379) (by ring)
  have q6 := prepend_eq (2) (Nat.succ_pos 1) q5 (c := 16384 * t + 24950) (by ring)
  have q7 := prepend_eq (10) (Nat.succ_pos 9) q6 (c := 172032 * t + 257879) (by ring)
  have q8 := prepend_eq (5) (Nat.succ_pos 4) q7 (c := 876544 * t + 1314345) (by ring)
  have q9 := prepend_eq (1) (Nat.succ_pos 0) q8 (c := 1048576 * t + 1572224) (by ring)
  have q10 := prepend_eq (64 * t + 95) (Nat.add_pos_right _ (Nat.succ_pos 94)) q9 (c := (8192 * t + 12275) ^ 2) (by ring)
  have q11 := prepend_eq (4) (Nat.succ_pos 3) q10 (c := (16384 * t + 24582) ^ 2) (by ring)
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

lemma aff6_16384_8198_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 16384 = 8198) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h8198 : n = 8198
  · subst h8198; exact ⟨9, by decide, by decide, by decide, by have hs : cfLen 8198 9 = 3 := S 8 8 rfl (S 7 1 rfl (S 0 0 rfl (Z 1))); have hq : cfLen 67207204 81 = 6 := S 80 46 rfl (S 45 35 rfl (S 34 11 rfl (S 10 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))); change cfLen 67207204 81 = 2 * cfLen 8198 9; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 16384 * t + 24582 := ⟨(n - 24582) / 16384, by omega⟩
  exact ⟨8192 * t + 12275, aff6_16384_8198 t⟩

lemma aff6_16384_8902 (t : ℕ) :
    1 ≤ (8192 * t + 12627) ∧ (8192 * t + 12627) ≤ (16384 * t + 25286) ∧ Nat.gcd (16384 * t + 25286) (8192 * t + 12627) = 1 ∧
    cfLen ((16384 * t + 25286) ^ 2) ((8192 * t + 12627) ^ 2) = 2 * cfLen (16384 * t + 25286) (8192 * t + 12627) := by
  have s0 := terminal (6) (by decide)
  have s1 := prepend_eq (2) (Nat.succ_pos 1) s0 (c := 13) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 19) (rfl)
  have s3 := prepend_eq (1) (Nat.succ_pos 0) s2 (c := 32) (rfl)
  have s4 := prepend_eq (256 * t + 394) (Nat.add_pos_right _ (Nat.succ_pos 393)) s3 (c := 8192 * t + 12627) (by ring)
  have s5 := prepend_eq (2) (Nat.succ_pos 1) s4 (c := 16384 * t + 25286) (by ring)
  have q0 := terminal (431) (by decide)
  have q1 := prepend_eq (6) (Nat.succ_pos 5) q0 (c := 2587) (rfl)
  have q2 := prepend_eq (3) (Nat.succ_pos 2) q1 (c := 8192) (rfl)
  have q3 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q2 (c := 8192 * t + 10779) (by ring)
  have q4 := prepend_eq (4) (Nat.succ_pos 3) q3 (c := 32768 * t + 51308) (by ring)
  have q5 := prepend_eq (2) (Nat.succ_pos 1) q4 (c := 73728 * t + 113395) (by ring)
  have q6 := prepend_eq (2) (Nat.succ_pos 1) q5 (c := 180224 * t + 278098) (by ring)
  have q7 := prepend_eq (2) (Nat.succ_pos 1) q6 (c := 434176 * t + 669591) (by ring)
  have q8 := prepend_eq (1) (Nat.succ_pos 0) q7 (c := 614400 * t + 947689) (by ring)
  have q9 := prepend_eq (1) (Nat.succ_pos 0) q8 (c := 1048576 * t + 1617280) (by ring)
  have q10 := prepend_eq (64 * t + 98) (Nat.add_pos_right _ (Nat.succ_pos 97)) q9 (c := (8192 * t + 12627) ^ 2) (by ring)
  have q11 := prepend_eq (4) (Nat.succ_pos 3) q10 (c := (16384 * t + 25286) ^ 2) (by ring)
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

lemma aff6_16384_8902_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 16384 = 8902) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h8902 : n = 8902
  · subst h8902; exact ⟨15, by decide, by decide, by decide, by have hs : cfLen 8902 15 = 3 := S 14 7 rfl (S 6 1 rfl (S 0 0 rfl (Z 1))); have hq : cfLen 79245604 225 = 6 := S 224 154 rfl (S 153 71 rfl (S 70 12 rfl (S 11 11 rfl (S 10 1 rfl (S 0 0 rfl (Z 1)))))); change cfLen 79245604 225 = 2 * cfLen 8902 15; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 16384 * t + 25286 := ⟨(n - 25286) / 16384, by omega⟩
  exact ⟨8192 * t + 12627, aff6_16384_8902 t⟩

lemma aff6_16384_9638 (t : ℕ) :
    1 ≤ (8192 * t + 12995) ∧ (8192 * t + 12995) ≤ (16384 * t + 26022) ∧ Nat.gcd (16384 * t + 26022) (8192 * t + 12995) = 1 ∧
    cfLen ((16384 * t + 26022) ^ 2) ((8192 * t + 12995) ^ 2) = 2 * cfLen (16384 * t + 26022) (8192 * t + 12995) := by
  have s0 := terminal (2) (by decide)
  have s1 := prepend_eq (1) (Nat.succ_pos 0) s0 (c := 3) (rfl)
  have s2 := prepend_eq (10) (Nat.succ_pos 9) s1 (c := 32) (rfl)
  have s3 := prepend_eq (256 * t + 406) (Nat.add_pos_right _ (Nat.succ_pos 405)) s2 (c := 8192 * t + 12995) (by ring)
  have s4 := prepend_eq (2) (Nat.succ_pos 1) s3 (c := 16384 * t + 26022) (by ring)
  have q0 := terminal (234) (by decide)
  have q1 := prepend_eq (17) (Nat.succ_pos 16) q0 (c := 3979) (rfl)
  have q2 := prepend_eq (2) (Nat.succ_pos 1) q1 (c := 8192) (rfl)
  have q3 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q2 (c := 8192 * t + 12171) (by ring)
  have q4 := prepend_eq (9) (Nat.succ_pos 8) q3 (c := 73728 * t + 117731) (by ring)
  have q5 := prepend_eq (1) (Nat.succ_pos 0) q4 (c := 81920 * t + 129902) (by ring)
  have q6 := prepend_eq (5) (Nat.succ_pos 4) q5 (c := 483328 * t + 767241) (by ring)
  have q7 := prepend_eq (2) (Nat.succ_pos 1) q6 (c := 1048576 * t + 1664384) (by ring)
  have q8 := prepend_eq (64 * t + 101) (Nat.add_pos_right _ (Nat.succ_pos 100)) q7 (c := (8192 * t + 12995) ^ 2) (by ring)
  have q9 := prepend_eq (4) (Nat.succ_pos 3) q8 (c := (16384 * t + 26022) ^ 2) (by ring)
  exact ⟨by omega, by omega, s4.2.2.1, by rw [s4.2.2.2, q9.2.2.2]⟩

lemma aff6_16384_9638_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 16384 = 9638) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h9638 : n = 9638
  · subst h9638; exact ⟨7, by decide, by decide, by decide, by have hs : cfLen 9638 7 = 3 := S 6 6 rfl (S 5 1 rfl (S 0 0 rfl (Z 1))); have hq : cfLen 92891044 49 = 6 := S 48 29 rfl (S 28 20 rfl (S 19 9 rfl (S 8 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))); change cfLen 92891044 49 = 2 * cfLen 9638 7; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 16384 * t + 26022 := ⟨(n - 26022) / 16384, by omega⟩
  exact ⟨8192 * t + 12995, aff6_16384_9638 t⟩

lemma aff6_16384_9926 (t : ℕ) :
    1 ≤ (8192 * t + 13171) ∧ (8192 * t + 13171) ≤ (16384 * t + 26310) ∧ Nat.gcd (16384 * t + 26310) (8192 * t + 13171) = 1 ∧
    cfLen ((16384 * t + 26310) ^ 2) ((8192 * t + 13171) ^ 2) = 2 * cfLen (16384 * t + 26310) (8192 * t + 13171) := by
  have s0 := terminal (6) (by decide)
  have s1 := prepend_eq (2) (Nat.succ_pos 1) s0 (c := 13) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 19) (rfl)
  have s3 := prepend_eq (1) (Nat.succ_pos 0) s2 (c := 32) (rfl)
  have s4 := prepend_eq (256 * t + 410) (Nat.add_pos_right _ (Nat.succ_pos 409)) s3 (c := 8192 * t + 13139) (by ring)
  have s5 := prepend_eq (1) (Nat.succ_pos 0) s4 (c := 8192 * t + 13171) (by ring)
  have s6 := prepend_eq (1) (Nat.succ_pos 0) s5 (c := 16384 * t + 26310) (by ring)
  have q0 := terminal (21) (by decide)
  have q1 := prepend_eq (1) (Nat.succ_pos 0) q0 (c := 22) (rfl)
  have q2 := prepend_eq (1) (Nat.succ_pos 0) q1 (c := 43) (rfl)
  have q3 := prepend_eq (190) (Nat.succ_pos 189) q2 (c := 8192) (rfl)
  have q4 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q3 (c := 8192 * t + 8235) (by ring)
  have q5 := prepend_eq (1) (Nat.succ_pos 0) q4 (c := 8192 * t + 16427) (by ring)
  have q6 := prepend_eq (1) (Nat.succ_pos 0) q5 (c := 16384 * t + 24662) (by ring)
  have q7 := prepend_eq (1) (Nat.succ_pos 0) q6 (c := 24576 * t + 41089) (by ring)
  have q8 := prepend_eq (1) (Nat.succ_pos 0) q7 (c := 40960 * t + 65751) (by ring)
  have q9 := prepend_eq (24) (Nat.succ_pos 23) q8 (c := 1007616 * t + 1619113) (by ring)
  have q10 := prepend_eq (1) (Nat.succ_pos 0) q9 (c := 1048576 * t + 1684864) (by ring)
  have q11 := prepend_eq (64 * t + 101) (Nat.add_pos_right _ (Nat.succ_pos 100)) q10 (c := 67108864 * t ^ 2 + 214745088 * t + 171790377) (by ring)
  have q12 := prepend_eq (1) (Nat.succ_pos 0) q11 (c := (8192 * t + 13171) ^ 2) (by ring)
  have q13 := prepend_eq (3) (Nat.succ_pos 2) q12 (c := (16384 * t + 26310) ^ 2) (by ring)
  exact ⟨by omega, by omega, s6.2.2.1, by rw [s6.2.2.2, q13.2.2.2]⟩

lemma aff6_16384_9926_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 16384 = 9926) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h9926 : n = 9926
  · subst h9926; exact ⟨17, by decide, by decide, by decide, by have hs : cfLen 9926 17 = 4 := S 16 15 rfl (S 14 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))); have hq : cfLen 98525476 289 = 8 := S 288 174 rfl (S 173 115 rfl (S 114 59 rfl (S 58 56 rfl (S 55 3 rfl (S 2 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))))); change cfLen 98525476 289 = 2 * cfLen 9926 17; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 16384 * t + 26310 := ⟨(n - 26310) / 16384, by omega⟩
  exact ⟨8192 * t + 13171, aff6_16384_9926 t⟩

lemma aff6_16384_10246 (t : ℕ) :
    1 ≤ (8192 * t + 13299) ∧ (8192 * t + 13299) ≤ (16384 * t + 26630) ∧ Nat.gcd (16384 * t + 26630) (8192 * t + 13299) = 1 ∧
    cfLen ((16384 * t + 26630) ^ 2) ((8192 * t + 13299) ^ 2) = 2 * cfLen (16384 * t + 26630) (8192 * t + 13299) := by
  have s0 := terminal (6) (by decide)
  have s1 := prepend_eq (2) (Nat.succ_pos 1) s0 (c := 13) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 19) (rfl)
  have s3 := prepend_eq (1) (Nat.succ_pos 0) s2 (c := 32) (rfl)
  have s4 := prepend_eq (256 * t + 415) (Nat.add_pos_right _ (Nat.succ_pos 414)) s3 (c := 8192 * t + 13299) (by ring)
  have s5 := prepend_eq (2) (Nat.succ_pos 1) s4 (c := 16384 * t + 26630) (by ring)
  have q0 := terminal (71) (by decide)
  have q1 := prepend_eq (4) (Nat.succ_pos 3) q0 (c := 285) (rfl)
  have q2 := prepend_eq (3) (Nat.succ_pos 2) q1 (c := 926) (rfl)
  have q3 := prepend_eq (1) (Nat.succ_pos 0) q2 (c := 1211) (rfl)
  have q4 := prepend_eq (6) (Nat.succ_pos 5) q3 (c := 8192) (rfl)
  have q5 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q4 (c := 8192 * t + 9403) (by ring)
  have q6 := prepend_eq (2) (Nat.succ_pos 1) q5 (c := 16384 * t + 26998) (by ring)
  have q7 := prepend_eq (10) (Nat.succ_pos 9) q6 (c := 172032 * t + 279383) (by ring)
  have q8 := prepend_eq (5) (Nat.succ_pos 4) q7 (c := 876544 * t + 1423913) (by ring)
  have q9 := prepend_eq (1) (Nat.succ_pos 0) q8 (c := 1048576 * t + 1703296) (by ring)
  have q10 := prepend_eq (64 * t + 103) (Nat.add_pos_right _ (Nat.succ_pos 102)) q9 (c := (8192 * t + 13299) ^ 2) (by ring)
  have q11 := prepend_eq (4) (Nat.succ_pos 3) q10 (c := (16384 * t + 26630) ^ 2) (by ring)
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

lemma aff6_16384_10246_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 16384 = 10246) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h10246 : n = 10246
  · subst h10246; exact ⟨3, by decide, by decide, by decide, by have hs : cfLen 10246 3 = 2 := S 2 1 rfl (S 0 0 rfl (Z 1)); have hq : cfLen 104980516 9 = 4 := S 8 7 rfl (S 6 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))); change cfLen 104980516 9 = 2 * cfLen 10246 3; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 16384 * t + 26630 := ⟨(n - 26630) / 16384, by omega⟩
  exact ⟨8192 * t + 13299, aff6_16384_10246 t⟩

lemma aff6_16384_12102 (t : ℕ) :
    1 ≤ (8192 * t + 14227) ∧ (8192 * t + 14227) ≤ (16384 * t + 28486) ∧ Nat.gcd (16384 * t + 28486) (8192 * t + 14227) = 1 ∧
    cfLen ((16384 * t + 28486) ^ 2) ((8192 * t + 14227) ^ 2) = 2 * cfLen (16384 * t + 28486) (8192 * t + 14227) := by
  have s0 := terminal (6) (by decide)
  have s1 := prepend_eq (2) (Nat.succ_pos 1) s0 (c := 13) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 19) (rfl)
  have s3 := prepend_eq (1) (Nat.succ_pos 0) s2 (c := 32) (rfl)
  have s4 := prepend_eq (256 * t + 444) (Nat.add_pos_right _ (Nat.succ_pos 443)) s3 (c := 8192 * t + 14227) (by ring)
  have s5 := prepend_eq (2) (Nat.succ_pos 1) s4 (c := 16384 * t + 28486) (by ring)
  have q0 := terminal (2) (by decide)
  have q1 := prepend_eq (45) (Nat.succ_pos 44) q0 (c := 91) (rfl)
  have q2 := prepend_eq (90) (Nat.succ_pos 89) q1 (c := 8192) (rfl)
  have q3 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q2 (c := 8192 * t + 8283) (by ring)
  have q4 := prepend_eq (1) (Nat.succ_pos 0) q3 (c := 8192 * t + 16475) (by ring)
  have q5 := prepend_eq (2) (Nat.succ_pos 1) q4 (c := 24576 * t + 41233) (by ring)
  have q6 := prepend_eq (1) (Nat.succ_pos 0) q5 (c := 32768 * t + 57708) (by ring)
  have q7 := prepend_eq (1) (Nat.succ_pos 0) q6 (c := 57344 * t + 98941) (by ring)
  have q8 := prepend_eq (1) (Nat.succ_pos 0) q7 (c := 90112 * t + 156649) (by ring)
  have q9 := prepend_eq (11) (Nat.succ_pos 10) q8 (c := 1048576 * t + 1822080) (by ring)
  have q10 := prepend_eq (64 * t + 111) (Nat.add_pos_right _ (Nat.succ_pos 110)) q9 (c := (8192 * t + 14227) ^ 2) (by ring)
  have q11 := prepend_eq (4) (Nat.succ_pos 3) q10 (c := (16384 * t + 28486) ^ 2) (by ring)
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

lemma aff6_16384_12102_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 16384 = 12102) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h12102 : n = 12102
  · subst h12102; exact ⟨13, by decide, by decide, by decide, by have hs : cfLen 12102 13 = 3 := S 12 12 rfl (S 11 1 rfl (S 0 0 rfl (Z 1))); have hq : cfLen 146458404 169 = 6 := S 168 131 rfl (S 130 38 rfl (S 37 17 rfl (S 16 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1)))))); change cfLen 146458404 169 = 2 * cfLen 12102 13; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 16384 * t + 28486 := ⟨(n - 28486) / 16384, by omega⟩
  exact ⟨8192 * t + 14227, aff6_16384_12102 t⟩

lemma aff6_16384_12550 (t : ℕ) :
    1 ≤ (8192 * t + 14451) ∧ (8192 * t + 14451) ≤ (16384 * t + 28934) ∧ Nat.gcd (16384 * t + 28934) (8192 * t + 14451) = 1 ∧
    cfLen ((16384 * t + 28934) ^ 2) ((8192 * t + 14451) ^ 2) = 2 * cfLen (16384 * t + 28934) (8192 * t + 14451) := by
  have s0 := terminal (6) (by decide)
  have s1 := prepend_eq (2) (Nat.succ_pos 1) s0 (c := 13) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 19) (rfl)
  have s3 := prepend_eq (1) (Nat.succ_pos 0) s2 (c := 32) (rfl)
  have s4 := prepend_eq (256 * t + 451) (Nat.add_pos_right _ (Nat.succ_pos 450)) s3 (c := 8192 * t + 14451) (by ring)
  have s5 := prepend_eq (2) (Nat.succ_pos 1) s4 (c := 16384 * t + 28934) (by ring)
  have q0 := terminal (4) (by decide)
  have q1 := prepend_eq (39) (Nat.succ_pos 38) q0 (c := 157) (rfl)
  have q2 := prepend_eq (7) (Nat.succ_pos 6) q1 (c := 1103) (rfl)
  have q3 := prepend_eq (2) (Nat.succ_pos 1) q2 (c := 2363) (rfl)
  have q4 := prepend_eq (3) (Nat.succ_pos 2) q3 (c := 8192) (rfl)
  have q5 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q4 (c := 8192 * t + 10555) (by ring)
  have q6 := prepend_eq (2) (Nat.succ_pos 1) q5 (c := 16384 * t + 29302) (by ring)
  have q7 := prepend_eq (10) (Nat.succ_pos 9) q6 (c := 172032 * t + 303575) (by ring)
  have q8 := prepend_eq (5) (Nat.succ_pos 4) q7 (c := 876544 * t + 1547177) (by ring)
  have q9 := prepend_eq (1) (Nat.succ_pos 0) q8 (c := 1048576 * t + 1850752) (by ring)
  have q10 := prepend_eq (64 * t + 112) (Nat.add_pos_right _ (Nat.succ_pos 111)) q9 (c := (8192 * t + 14451) ^ 2) (by ring)
  have q11 := prepend_eq (4) (Nat.succ_pos 3) q10 (c := (16384 * t + 28934) ^ 2) (by ring)
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

lemma aff6_16384_12550_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 16384 = 12550) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h12550 : n = 12550
  · subst h12550; exact ⟨3, by decide, by decide, by decide, by have hs : cfLen 12550 3 = 2 := S 2 1 rfl (S 0 0 rfl (Z 1)); have hq : cfLen 157502500 9 = 4 := S 8 7 rfl (S 6 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))); change cfLen 157502500 9 = 2 * cfLen 12550 3; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 16384 * t + 28934 := ⟨(n - 28934) / 16384, by omega⟩
  exact ⟨8192 * t + 14451, aff6_16384_12550 t⟩

lemma aff6_16384_12806 (t : ℕ) :
    1 ≤ (8192 * t + 22803) ∧ (8192 * t + 22803) ≤ (16384 * t + 45574) ∧ Nat.gcd (16384 * t + 45574) (8192 * t + 22803) = 1 ∧
    cfLen ((16384 * t + 45574) ^ 2) ((8192 * t + 22803) ^ 2) = 2 * cfLen (16384 * t + 45574) (8192 * t + 22803) := by
  have s0 := terminal (6) (by decide)
  have s1 := prepend_eq (2) (Nat.succ_pos 1) s0 (c := 13) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 19) (rfl)
  have s3 := prepend_eq (1) (Nat.succ_pos 0) s2 (c := 32) (rfl)
  have s4 := prepend_eq (256 * t + 711) (Nat.add_pos_right _ (Nat.succ_pos 710)) s3 (c := 8192 * t + 22771) (by ring)
  have s5 := prepend_eq (1) (Nat.succ_pos 0) s4 (c := 8192 * t + 22803) (by ring)
  have s6 := prepend_eq (1) (Nat.succ_pos 0) s5 (c := 16384 * t + 45574) (by ring)
  have q0 := terminal (282) (by decide)
  have q1 := prepend_eq (2) (Nat.succ_pos 1) q0 (c := 565) (rfl)
  have q2 := prepend_eq (13) (Nat.succ_pos 12) q1 (c := 7627) (rfl)
  have q3 := prepend_eq (1) (Nat.succ_pos 0) q2 (c := 8192) (rfl)
  have q4 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q3 (c := 8192 * t + 15819) (by ring)
  have q5 := prepend_eq (1) (Nat.succ_pos 0) q4 (c := 8192 * t + 24011) (by ring)
  have q6 := prepend_eq (5) (Nat.succ_pos 4) q5 (c := 49152 * t + 135874) (by ring)
  have q7 := prepend_eq (1) (Nat.succ_pos 0) q6 (c := 57344 * t + 159885) (by ring)
  have q8 := prepend_eq (2) (Nat.succ_pos 1) q7 (c := 163840 * t + 455644) (by ring)
  have q9 := prepend_eq (1) (Nat.succ_pos 0) q8 (c := 221184 * t + 615529) (by ring)
  have q10 := prepend_eq (4) (Nat.succ_pos 3) q9 (c := 1048576 * t + 2917760) (by ring)
  have q11 := prepend_eq (64 * t + 177) (Nat.add_pos_right _ (Nat.succ_pos 176)) q10 (c := 67108864 * t ^ 2 + 372555776 * t + 517059049) (by ring)
  have q12 := prepend_eq (1) (Nat.succ_pos 0) q11 (c := (8192 * t + 22803) ^ 2) (by ring)
  have q13 := prepend_eq (3) (Nat.succ_pos 2) q12 (c := (16384 * t + 45574) ^ 2) (by ring)
  exact ⟨by omega, by omega, s6.2.2.1, by rw [s6.2.2.2, q13.2.2.2]⟩

lemma aff6_16384_12806_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 16384 = 12806) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h12806 : n = 12806
  · subst h12806; exact ⟨9, by decide, by decide, by decide, by have hs : cfLen 12806 9 = 3 := S 8 8 rfl (S 7 1 rfl (S 0 0 rfl (Z 1))); have hq : cfLen 163993636 81 = 6 := S 80 64 rfl (S 63 17 rfl (S 16 13 rfl (S 12 4 rfl (S 3 1 rfl (S 0 0 rfl (Z 1)))))); change cfLen 163993636 81 = 2 * cfLen 12806 9; rw [hs, hq]⟩
  by_cases h29190 : n = 29190
  · subst h29190; exact ⟨19, by decide, by decide, by decide, by have hs : cfLen 29190 19 = 3 := S 18 6 rfl (S 5 1 rfl (S 0 0 rfl (Z 1))); have hq : cfLen 852056100 361 = 6 := S 360 74 rfl (S 73 65 rfl (S 64 9 rfl (S 8 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))))); change cfLen 852056100 361 = 2 * cfLen 29190 19; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 16384 * t + 45574 := ⟨(n - 45574) / 16384, by omega⟩
  exact ⟨8192 * t + 22803, aff6_16384_12806 t⟩

lemma aff6_16384_13318 (t : ℕ) :
    1 ≤ (8192 * t + 14835) ∧ (8192 * t + 14835) ≤ (16384 * t + 29702) ∧ Nat.gcd (16384 * t + 29702) (8192 * t + 14835) = 1 ∧
    cfLen ((16384 * t + 29702) ^ 2) ((8192 * t + 14835) ^ 2) = 2 * cfLen (16384 * t + 29702) (8192 * t + 14835) := by
  have s0 := terminal (6) (by decide)
  have s1 := prepend_eq (2) (Nat.succ_pos 1) s0 (c := 13) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 19) (rfl)
  have s3 := prepend_eq (1) (Nat.succ_pos 0) s2 (c := 32) (rfl)
  have s4 := prepend_eq (256 * t + 463) (Nat.add_pos_right _ (Nat.succ_pos 462)) s3 (c := 8192 * t + 14835) (by ring)
  have s5 := prepend_eq (2) (Nat.succ_pos 1) s4 (c := 16384 * t + 29702) (by ring)
  have q0 := terminal (3) (by decide)
  have q1 := prepend_eq (16) (Nat.succ_pos 15) q0 (c := 49) (rfl)
  have q2 := prepend_eq (55) (Nat.succ_pos 54) q1 (c := 2698) (rfl)
  have q3 := prepend_eq (1) (Nat.succ_pos 0) q2 (c := 2747) (rfl)
  have q4 := prepend_eq (2) (Nat.succ_pos 1) q3 (c := 8192) (rfl)
  have q5 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q4 (c := 8192 * t + 10939) (by ring)
  have q6 := prepend_eq (2) (Nat.succ_pos 1) q5 (c := 16384 * t + 30070) (by ring)
  have q7 := prepend_eq (10) (Nat.succ_pos 9) q6 (c := 172032 * t + 311639) (by ring)
  have q8 := prepend_eq (5) (Nat.succ_pos 4) q7 (c := 876544 * t + 1588265) (by ring)
  have q9 := prepend_eq (1) (Nat.succ_pos 0) q8 (c := 1048576 * t + 1899904) (by ring)
  have q10 := prepend_eq (64 * t + 115) (Nat.add_pos_right _ (Nat.succ_pos 114)) q9 (c := (8192 * t + 14835) ^ 2) (by ring)
  have q11 := prepend_eq (4) (Nat.succ_pos 3) q10 (c := (16384 * t + 29702) ^ 2) (by ring)
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

lemma aff6_16384_13318_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 16384 = 13318) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h13318 : n = 13318
  · subst h13318; exact ⟨39, by decide, by decide, by decide, by have hs : cfLen 13318 39 = 3 := S 38 19 rfl (S 18 1 rfl (S 0 0 rfl (Z 1))); have hq : cfLen 177369124 1521 = 6 := S 1520 751 rfl (S 750 19 rfl (S 18 10 rfl (S 9 9 rfl (S 8 1 rfl (S 0 0 rfl (Z 1)))))); change cfLen 177369124 1521 = 2 * cfLen 13318 39; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 16384 * t + 29702 := ⟨(n - 29702) / 16384, by omega⟩
  exact ⟨8192 * t + 14835, aff6_16384_13318 t⟩

lemma aff6_16384_14854 (t : ℕ) :
    1 ≤ (8192 * t + 15603) ∧ (8192 * t + 15603) ≤ (16384 * t + 31238) ∧ Nat.gcd (16384 * t + 31238) (8192 * t + 15603) = 1 ∧
    cfLen ((16384 * t + 31238) ^ 2) ((8192 * t + 15603) ^ 2) = 2 * cfLen (16384 * t + 31238) (8192 * t + 15603) := by
  have s0 := terminal (6) (by decide)
  have s1 := prepend_eq (2) (Nat.succ_pos 1) s0 (c := 13) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 19) (rfl)
  have s3 := prepend_eq (1) (Nat.succ_pos 0) s2 (c := 32) (rfl)
  have s4 := prepend_eq (256 * t + 487) (Nat.add_pos_right _ (Nat.succ_pos 486)) s3 (c := 8192 * t + 15603) (by ring)
  have s5 := prepend_eq (2) (Nat.succ_pos 1) s4 (c := 16384 * t + 31238) (by ring)
  have q0 := terminal (2) (by decide)
  have q1 := prepend_eq (14) (Nat.succ_pos 13) q0 (c := 29) (rfl)
  have q2 := prepend_eq (40) (Nat.succ_pos 39) q1 (c := 1162) (rfl)
  have q3 := prepend_eq (3) (Nat.succ_pos 2) q2 (c := 3515) (rfl)
  have q4 := prepend_eq (2) (Nat.succ_pos 1) q3 (c := 8192) (rfl)
  have q5 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q4 (c := 8192 * t + 11707) (by ring)
  have q6 := prepend_eq (2) (Nat.succ_pos 1) q5 (c := 16384 * t + 31606) (by ring)
  have q7 := prepend_eq (10) (Nat.succ_pos 9) q6 (c := 172032 * t + 327767) (by ring)
  have q8 := prepend_eq (5) (Nat.succ_pos 4) q7 (c := 876544 * t + 1670441) (by ring)
  have q9 := prepend_eq (1) (Nat.succ_pos 0) q8 (c := 1048576 * t + 1998208) (by ring)
  have q10 := prepend_eq (64 * t + 121) (Nat.add_pos_right _ (Nat.succ_pos 120)) q9 (c := (8192 * t + 15603) ^ 2) (by ring)
  have q11 := prepend_eq (4) (Nat.succ_pos 3) q10 (c := (16384 * t + 31238) ^ 2) (by ring)
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

lemma aff6_16384_14854_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 16384 = 14854) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h14854 : n = 14854
  · subst h14854; exact ⟨3, by decide, by decide, by decide, by have hs : cfLen 14854 3 = 2 := S 2 1 rfl (S 0 0 rfl (Z 1)); have hq : cfLen 220641316 9 = 4 := S 8 7 rfl (S 6 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))); change cfLen 220641316 9 = 2 * cfLen 14854 3; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 16384 * t + 31238 := ⟨(n - 31238) / 16384, by omega⟩
  exact ⟨8192 * t + 15603, aff6_16384_14854 t⟩

lemma aff6_16384_16198 (t : ℕ) :
    1 ≤ (8192 * t + 16307) ∧ (8192 * t + 16307) ≤ (16384 * t + 32582) ∧ Nat.gcd (16384 * t + 32582) (8192 * t + 16307) = 1 ∧
    cfLen ((16384 * t + 32582) ^ 2) ((8192 * t + 16307) ^ 2) = 2 * cfLen (16384 * t + 32582) (8192 * t + 16307) := by
  have s0 := terminal (6) (by decide)
  have s1 := prepend_eq (2) (Nat.succ_pos 1) s0 (c := 13) (rfl)
  have s2 := prepend_eq (1) (Nat.succ_pos 0) s1 (c := 19) (rfl)
  have s3 := prepend_eq (1) (Nat.succ_pos 0) s2 (c := 32) (rfl)
  have s4 := prepend_eq (256 * t + 508) (Nat.add_pos_right _ (Nat.succ_pos 507)) s3 (c := 8192 * t + 16275) (by ring)
  have s5 := prepend_eq (1) (Nat.succ_pos 0) s4 (c := 8192 * t + 16307) (by ring)
  have s6 := prepend_eq (1) (Nat.succ_pos 0) s5 (c := 16384 * t + 32582) (by ring)
  have q0 := terminal (2) (by decide)
  have q1 := prepend_eq (30) (Nat.succ_pos 29) q0 (c := 61) (rfl)
  have q2 := prepend_eq (14) (Nat.succ_pos 13) q1 (c := 856) (rfl)
  have q3 := prepend_eq (1) (Nat.succ_pos 0) q2 (c := 917) (rfl)
  have q4 := prepend_eq (7) (Nat.succ_pos 6) q3 (c := 7275) (rfl)
  have q5 := prepend_eq (1) (Nat.succ_pos 0) q4 (c := 8192) (rfl)
  have q6 := prepend_eq (t + 1) (Nat.add_pos_right _ (Nat.succ_pos 0)) q5 (c := 8192 * t + 15467) (by ring)
  have q7 := prepend_eq (9) (Nat.succ_pos 8) q6 (c := 73728 * t + 147395) (by ring)
  have q8 := prepend_eq (1) (Nat.succ_pos 0) q7 (c := 81920 * t + 162862) (by ring)
  have q9 := prepend_eq (5) (Nat.succ_pos 4) q8 (c := 483328 * t + 961705) (by ring)
  have q10 := prepend_eq (2) (Nat.succ_pos 1) q9 (c := 1048576 * t + 2086272) (by ring)
  have q11 := prepend_eq (64 * t + 126) (Nat.add_pos_right _ (Nat.succ_pos 125)) q10 (c := 67108864 * t ^ 2 + 266125312 * t + 263831977) (by ring)
  have q12 := prepend_eq (1) (Nat.succ_pos 0) q11 (c := (8192 * t + 16307) ^ 2) (by ring)
  have q13 := prepend_eq (3) (Nat.succ_pos 2) q12 (c := (16384 * t + 32582) ^ 2) (by ring)
  exact ⟨by omega, by omega, s6.2.2.1, by rw [s6.2.2.2, q13.2.2.2]⟩

lemma aff6_16384_16198_all (n : ℕ) (hn : 71 ≤ n) (hmod : n % 16384 = 16198) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h16198 : n = 16198
  · subst h16198; exact ⟨27, by decide, by decide, by decide, by have hs : cfLen 16198 27 = 4 := S 26 25 rfl (S 24 2 rfl (S 1 1 rfl (S 0 0 rfl (Z 1)))); have hq : cfLen 262375204 729 = 8 := S 728 85 rfl (S 84 49 rfl (S 48 36 rfl (S 35 13 rfl (S 12 10 rfl (S 9 3 rfl (S 2 1 rfl (S 0 0 rfl (Z 1)))))))); change cfLen 262375204 729 = 2 * cfLen 16198 27; rw [hs, hq]⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 16384 * t + 32582 := ⟨(n - 32582) / 16384, by omega⟩
  exact ⟨8192 * t + 16307, aff6_16384_16198 t⟩

lemma solve_5plus (n : ℕ) (hn : 71 ≤ n) (h4 : n % 4 = 2)
    (h_done :
      n % 25 ∉ [4, 11, 17] →
      n % 125 ∉ [3, 5, 10, 30, 40, 43, 45, 63, 78, 80, 83, 85, 93, 98, 110, 120] →
      n % 625 ∉ [6, 12, 22, 24, 28, 32, 34, 47, 48, 49, 52, 72, 74, 77, 97, 99, 147, 149, 152, 169, 177, 194, 207, 212, 219, 221, 234, 246, 248, 258, 301, 321, 349, 362, 374, 381, 388, 396, 419, 433, 444, 452, 477, 482, 487, 496, 512, 547, 552, 558, 587, 594, 596] →
      n % 49 ∉ [6, 9, 18, 22, 34] →
      n % 343 ∉ [5, 10, 12, 14, 17, 21, 24, 28, 33, 47, 56, 63, 80, 84, 91, 112, 124, 128, 140, 143, 145, 151, 159, 161, 187, 189, 194, 196, 203, 215, 229, 231, 234, 250, 252, 280, 284, 287, 291, 322, 327, 336] →
      n % 121 ∉ [10, 13, 16, 24, 56, 64, 68, 71, 87, 93, 101, 115] →
      n % 169 ∉ [4, 12, 16, 20, 25, 38, 41, 42, 56, 69, 76, 79, 80, 87, 94, 97, 103, 107, 110, 120, 141, 145, 147, 148, 160, 162] →
      n % 289 ∉ [8, 13, 16, 20, 21, 25, 32, 33, 36, 47, 58, 67, 73, 75, 81, 93, 100, 104, 105, 106, 117, 127, 137, 149, 158, 159, 168, 174, 179, 190, 194, 236, 247, 278] →
      n % 361 ∉ [9, 16, 18, 21, 23, 35, 40, 45, 47, 56, 62, 81, 97, 101, 117, 123, 142, 156, 157, 161, 165, 172, 192, 193, 208, 234, 245, 249, 250, 251, 265, 269, 275, 279, 294, 310, 320, 329, 333, 348] →
      n % 529 ∉ [22, 25, 27, 29, 30, 34, 44, 80, 98, 117, 125, 140, 145, 146, 148, 165, 168, 172, 192, 219, 232, 233, 243, 254, 259, 261, 279, 288, 305, 314, 320, 324, 330, 342, 372, 379, 388, 390, 393, 402, 420, 424, 430, 441, 479, 481, 512, 518] →
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases hm25 : n % 25 ∈ [4, 11, 17]
  · exact solve_const_5 n (by omega) hm25
  by_cases hm125 : n % 125 ∈ [3, 5, 10, 30, 40, 43, 45, 63, 78, 80, 83, 85, 93, 98, 110, 120]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm125
    rcases hm125 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact aff5_mod125_3_all n hn (by omega)
    · exact aff5_mod125_5_all n hn (by omega)
    · exact aff5_mod125_10_all n hn (by omega)
    · exact aff5_mod125_30_all n hn (by omega)
    · exact aff5_mod125_40_all n hn (by omega)
    · exact aff5_mod125_43_all n hn (by omega)
    · exact aff5_mod125_45_all n hn (by omega)
    · exact aff5_mod125_63_all n hn (by omega)
    · exact aff5_mod125_78_all n hn (by omega)
    · exact aff5_mod125_80_all n hn (by omega)
    · exact aff5_mod125_83_all n hn (by omega)
    · exact aff5_mod125_85_all n hn (by omega)
    · exact aff5_mod125_93_all n hn (by omega)
    · exact aff5_mod125_98_all n hn (by omega)
    · exact aff5_mod125_110_all n hn (by omega)
    · exact aff5_mod125_120_all n hn (by omega)
  by_cases hm625 : n % 625 ∈ [6, 12, 22, 24, 28, 32, 34, 47, 48, 49, 52, 72, 74, 77, 97, 99, 147, 149, 152, 169, 177, 194, 207, 212, 219, 221, 234, 246, 248, 258, 301, 321, 349, 362, 374, 381, 388, 396, 419, 433, 444, 452, 477, 482, 487, 496, 512, 547, 552, 558, 587, 594, 596]
  · exact solve_const_25 n (by omega) hm625
  by_cases hm49 : n % 49 ∈ [6, 9, 18, 22, 34]
  · exact solve_const_7 n (by omega) hm49
  by_cases hm343 : n % 343 ∈ [5, 10, 12, 14, 17, 21, 24, 28, 33, 47, 56, 63, 80, 84, 91, 112, 124, 128, 140, 143, 145, 151, 159, 161, 187, 189, 194, 196, 203, 215, 229, 231, 234, 250, 252, 280, 284, 287, 291, 322, 327, 336]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm343
    rcases hm343 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact aff7_mod343_5_all n hn (by omega)
    · exact aff7_mod343_10_all n hn (by omega)
    · exact aff7_mod343_12_all n hn (by omega)
    · exact aff7_mod343_14_all n hn (by omega)
    · exact aff7_mod343_17_all n hn (by omega)
    · exact aff7_mod343_21_all n hn (by omega)
    · exact aff7_mod343_24_all n hn (by omega)
    · exact aff7_mod343_28_all n hn (by omega)
    · exact aff7_mod343_33_all n hn (by omega)
    · exact aff7_mod343_47_all n hn (by omega)
    · exact aff7_mod343_56_all n hn (by omega)
    · exact aff7_mod343_63_all n hn (by omega)
    · exact aff7_mod343_80_all n hn (by omega)
    · exact aff7_mod343_84_all n hn (by omega)
    · exact aff7_mod343_91_all n hn (by omega)
    · exact aff7_mod343_112_all n hn (by omega)
    · exact aff7_mod343_124_all n hn (by omega)
    · exact aff7_mod343_128_all n hn (by omega)
    · exact aff7_mod343_140_all n hn (by omega)
    · exact aff7_mod343_143_all n hn (by omega)
    · exact aff7_mod343_145_all n hn (by omega)
    · exact aff7_mod343_151_all n hn (by omega)
    · exact aff7_mod343_159_all n hn (by omega)
    · exact aff7_mod343_161_all n hn (by omega)
    · exact aff7_mod343_187_all n hn (by omega)
    · exact aff7_mod343_189_all n hn (by omega)
    · exact aff7_mod343_194_all n hn (by omega)
    · exact aff7_mod343_196_all n hn (by omega)
    · exact aff7_mod343_203_all n hn (by omega)
    · exact aff7_mod343_215_all n hn (by omega)
    · exact aff7_mod343_229_all n hn (by omega)
    · exact aff7_mod343_231_all n hn (by omega)
    · exact aff7_mod343_234_all n hn (by omega)
    · exact aff7_mod343_250_all n hn (by omega)
    · exact aff7_mod343_252_all n hn (by omega)
    · exact aff7_mod343_280_all n hn (by omega)
    · exact aff7_mod343_284_all n hn (by omega)
    · exact aff7_mod343_287_all n hn (by omega)
    · exact aff7_mod343_291_all n hn (by omega)
    · exact aff7_mod343_322_all n hn (by omega)
    · exact aff7_mod343_327_all n hn (by omega)
    · exact aff7_mod343_336_all n hn (by omega)
  by_cases hm121 : n % 121 ∈ [10, 13, 16, 24, 56, 64, 68, 71, 87, 93, 101, 115]
  · exact solve_const_11 n (by omega) hm121
  by_cases hm169 : n % 169 ∈ [4, 12, 16, 20, 25, 38, 41, 42, 56, 69, 76, 79, 80, 87, 94, 97, 103, 107, 110, 120, 141, 145, 147, 148, 160, 162]
  · exact solve_const_13 n (by omega) hm169
  by_cases hm289 : n % 289 ∈ [8, 13, 16, 20, 21, 25, 32, 33, 36, 47, 58, 67, 73, 75, 81, 93, 100, 104, 105, 106, 117, 127, 137, 149, 158, 159, 168, 174, 179, 190, 194, 236, 247, 278]
  · exact solve_const_17 n (by omega) hm289
  by_cases hm361 : n % 361 ∈ [9, 16, 18, 21, 23, 35, 40, 45, 47, 56, 62, 81, 97, 101, 117, 123, 142, 156, 157, 161, 165, 172, 192, 193, 208, 234, 245, 249, 250, 251, 265, 269, 275, 279, 294, 310, 320, 329, 333, 348]
  · exact solve_const_19 n (by omega) hm361
  by_cases hm529 : n % 529 ∈ [22, 25, 27, 29, 30, 34, 44, 80, 98, 117, 125, 140, 145, 146, 148, 165, 168, 172, 192, 219, 232, 233, 243, 254, 259, 261, 279, 288, 305, 314, 320, 324, 330, 342, 372, 379, 388, 390, 393, 402, 420, 424, 430, 441, 479, 481, 512, 518]
  · exact solve_const_23 n (by omega) hm529
  exact h_done hm25 hm125 hm625 hm49 hm343 hm121 hm169 hm289 hm361 hm529

lemma solve_3 (n : ℕ) (hn : 71 ≤ n) (h4 : n % 4 = 2)
    (h_div : n % 27 ∈ [0, 15, 24] →
      n % 25 ∉ [4, 11, 17] →
      n % 125 ∉ [3, 5, 10, 30, 40, 43, 45, 63, 78, 80, 83, 85, 93, 98, 110, 120] →
      n % 625 ∉ [6, 12, 22, 24, 28, 32, 34, 47, 48, 49, 52, 72, 74, 77, 97, 99, 147, 149, 152, 169, 177, 194, 207, 212, 219, 221, 234, 246, 248, 258, 301, 321, 349, 362, 374, 381, 388, 396, 419, 433, 444, 452, 477, 482, 487, 496, 512, 547, 552, 558, 587, 594, 596] →
      n % 49 ∉ [6, 9, 18, 22, 34] →
      n % 343 ∉ [5, 10, 12, 14, 17, 21, 24, 28, 33, 47, 56, 63, 80, 84, 91, 112, 124, 128, 140, 143, 145, 151, 159, 161, 187, 189, 194, 196, 203, 215, 229, 231, 234, 250, 252, 280, 284, 287, 291, 322, 327, 336] →
      n % 121 ∉ [10, 13, 16, 24, 56, 64, 68, 71, 87, 93, 101, 115] →
      n % 169 ∉ [4, 12, 16, 20, 25, 38, 41, 42, 56, 69, 76, 79, 80, 87, 94, 97, 103, 107, 110, 120, 141, 145, 147, 148, 160, 162] →
      n % 289 ∉ [8, 13, 16, 20, 21, 25, 32, 33, 36, 47, 58, 67, 73, 75, 81, 93, 100, 104, 105, 106, 117, 127, 137, 149, 158, 159, 168, 174, 179, 190, 194, 236, 247, 278] →
      n % 361 ∉ [9, 16, 18, 21, 23, 35, 40, 45, 47, 56, 62, 81, 97, 101, 117, 123, 142, 156, 157, 161, 165, 172, 192, 193, 208, 234, 245, 249, 250, 251, 265, 269, 275, 279, 294, 310, 320, 329, 333, 348] →
      n % 529 ∉ [22, 25, 27, 29, 30, 34, 44, 80, 98, 117, 125, 140, 145, 146, 148, 165, 168, 172, 192, 219, 232, 233, 243, 254, 259, 261, 279, 288, 305, 314, 320, 324, 330, 342, 372, 379, 388, 390, 393, 402, 420, 424, 430, 441, 479, 481, 512, 518] →
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k)
    (h_cop : n % 3 ≠ 0 → n % 9 ∉ [2, 4] → n % 27 ≠ 26 → n % 81 ∉ [8, 14, 17, 37, 52] →
      n % 729 ∉ [34, 41, 61, 64, 97, 122, 142, 160, 194, 250, 268, 275, 305, 313, 352, 358, 386, 446, 484, 509, 574, 592, 680, 712] →
      n % 25 ∉ [4, 11, 17] →
      n % 125 ∉ [3, 5, 10, 30, 40, 43, 45, 63, 78, 80, 83, 85, 93, 98, 110, 120] →
      n % 625 ∉ [6, 12, 22, 24, 28, 32, 34, 47, 48, 49, 52, 72, 74, 77, 97, 99, 147, 149, 152, 169, 177, 194, 207, 212, 219, 221, 234, 246, 248, 258, 301, 321, 349, 362, 374, 381, 388, 396, 419, 433, 444, 452, 477, 482, 487, 496, 512, 547, 552, 558, 587, 594, 596] →
      n % 49 ∉ [6, 9, 18, 22, 34] →
      n % 343 ∉ [5, 10, 12, 14, 17, 21, 24, 28, 33, 47, 56, 63, 80, 84, 91, 112, 124, 128, 140, 143, 145, 151, 159, 161, 187, 189, 194, 196, 203, 215, 229, 231, 234, 250, 252, 280, 284, 287, 291, 322, 327, 336] →
      n % 121 ∉ [10, 13, 16, 24, 56, 64, 68, 71, 87, 93, 101, 115] →
      n % 169 ∉ [4, 12, 16, 20, 25, 38, 41, 42, 56, 69, 76, 79, 80, 87, 94, 97, 103, 107, 110, 120, 141, 145, 147, 148, 160, 162] →
      n % 289 ∉ [8, 13, 16, 20, 21, 25, 32, 33, 36, 47, 58, 67, 73, 75, 81, 93, 100, 104, 105, 106, 117, 127, 137, 149, 158, 159, 168, 174, 179, 190, 194, 236, 247, 278] →
      n % 361 ∉ [9, 16, 18, 21, 23, 35, 40, 45, 47, 56, 62, 81, 97, 101, 117, 123, 142, 156, 157, 161, 165, 172, 192, 193, 208, 234, 245, 249, 250, 251, 265, 269, 275, 279, 294, 310, 320, 329, 333, 348] →
      n % 529 ∉ [22, 25, 27, 29, 30, 34, 44, 80, 98, 117, 125, 140, 145, 146, 148, 165, 168, 172, 192, 219, 232, 233, 243, 254, 259, 261, 279, 288, 305, 314, 320, 324, 330, 342, 372, 379, 388, 390, 393, 402, 420, 424, 430, 441, 479, 481, 512, 518] →
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h3 : n % 3 = 0
  · have h27 : n % 27 = 3 ∨ n % 27 = 6 ∨ n % 27 = 9 ∨ n % 27 = 12 ∨ n % 27 = 18 ∨ n % 27 = 21 ∨ n % 27 ∈ [0, 15, 24] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    rcases h27 with h | h | h | h | h | h | h
    · exact aff3_mod27_3_all n hn (by omega)
    · exact aff3_mod27_6_all n hn (by omega)
    · exact aff3_mod27_9_all n hn (by omega)
    · exact aff3_mod27_12_all n hn (by omega)
    · exact aff3_mod27_18_all n hn (by omega)
    · exact aff3_mod27_21_all n hn (by omega)
    · exact solve_5plus n hn h4 (h_div h)
  · by_cases hm9 : n % 9 ∈ [2, 4]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm9
      rcases hm9 with h | h
      · exact aff3_mod9_2_all n hn (by omega)
      · exact solve_const_3 n (by omega) (by simp [h])
    by_cases hm27 : n % 27 = 26
    · exact aff3_mod27_26_all n hn (by omega)
    by_cases hm81 : n % 81 ∈ [8, 14, 17, 37, 52]
    · exact solve_const_9 n (by omega) hm81
    by_cases hm729 : n % 729 ∈ [34, 41, 61, 64, 97, 122, 142, 160, 194, 250, 268, 275, 305, 313, 352, 358, 386, 446, 484, 509, 574, 592, 680, 712]
    · exact solve_const_27 n (by omega) hm729
    exact solve_5plus n hn h4 (h_cop h3 hm9 hm27 hm81 hm729)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a336344_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 n hn h32
  rcases h32 with h6 | h30
  · by_cases hm6 : n % 2048 ∈ [38, 166, 358, 390, 486, 614, 1542, 1830, 1958]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm6
      rcases hm6 with h | h | h | h | h | h | h | h | h
      · exact aff6_2048_38_all n hn h
      · exact aff6_2048_166_all n hn h
      · exact aff6_2048_358_all n hn h
      · exact aff6_2048_390_all n hn h
      · exact aff6_2048_486_all n hn h
      · exact aff6_2048_614_all n hn h
      · exact aff6_2048_1542_all n hn h
      · exact aff6_2048_1830_all n hn h
      · exact aff6_2048_1958_all n hn h
    by_cases hm16k : n % 16384 ∈ [646, 838, 1350, 1670, 2630, 3142, 3718, 4422, 4678, 4934, 5510, 6214, 6982, 7110, 7846, 8198, 8902, 9638, 9926, 10246, 12102, 12550, 12806, 13318, 14854, 16198]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm16k
      rcases hm16k with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · exact aff6_16384_646_all n hn h
      · exact aff6_16384_838_all n hn h
      · exact aff6_16384_1350_all n hn h
      · exact aff6_16384_1670_all n hn h
      · exact aff6_16384_2630_all n hn h
      · exact aff6_16384_3142_all n hn h
      · exact aff6_16384_3718_all n hn h
      · exact aff6_16384_4422_all n hn h
      · exact aff6_16384_4678_all n hn h
      · exact aff6_16384_4934_all n hn h
      · exact aff6_16384_5510_all n hn h
      · exact aff6_16384_6214_all n hn h
      · exact aff6_16384_6982_all n hn h
      · exact aff6_16384_7110_all n hn h
      · exact aff6_16384_7846_all n hn h
      · exact aff6_16384_8198_all n hn h
      · exact aff6_16384_8902_all n hn h
      · exact aff6_16384_9638_all n hn h
      · exact aff6_16384_9926_all n hn h
      · exact aff6_16384_10246_all n hn h
      · exact aff6_16384_12102_all n hn h
      · exact aff6_16384_12550_all n hn h
      · exact aff6_16384_12806_all n hn h
      · exact aff6_16384_13318_all n hn h
      · exact aff6_16384_14854_all n hn h
      · exact aff6_16384_16198_all n hn h
    exact solve_3 n hn (by omega) (fun h27 => h1 n hn h6 h27 hm6 hm16k) (fun h3n hm9 hm27 hm81 hm729 => h2 n hn h6 h3n hm9 hm27 hm81 hm729 hm6 hm16k)
  · by_cases hm256 : n % 256 ∈ [30, 62, 190]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm256
      rcases hm256 with h | h | h
      · exact aff30_256_30_all n hn h
      · exact aff30_256_62_all n hn h
      · exact aff30_256_190_all n hn h
    by_cases hm2048 : n % 2048 ∈ [158, 478, 510, 1022, 1374, 1438, 1534, 1694, 1918]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm2048
      rcases hm2048 with h | h | h | h | h | h | h | h | h
      · exact aff30_2048_158_all n hn h
      · exact aff30_2048_478_all n hn h
      · exact aff30_2048_510_all n hn h
      · exact aff30_2048_1022_all n hn h
      · exact aff30_2048_1374_all n hn h
      · exact aff30_2048_1438_all n hn h
      · exact aff30_2048_1534_all n hn h
      · exact aff30_2048_1694_all n hn h
      · exact aff30_2048_1918_all n hn h
    exact solve_3 n hn (by omega) (fun h27 => h3 n hn h30 h27 hm256 hm2048) (fun h3n hm9 hm27 hm81 hm729 => h4 n hn h30 h3n hm9 hm27 hm81 hm729 hm256 hm2048)

end OMA.R_oeis_a336344_R1_H2_R1_H2_R1
