import OMAReductions.R_oeis_a007377_R1

/-!
Reduction oeis-a007377.R1.H2.R1 of step oeis-a007377.R1.H2 (`2^k` has a decimal digit `0` for
every `k > 10^9`).

Since `2^500 ≡ 1 (mod 625)` and `16 ∣ 2^k` for `k ≥ 4`, the last four decimal digits of `2^k`
(that is, `2^k mod 10^4`) depend only on `k mod 500` once `k ≥ 500`: they equal those of
`2^(k mod 500 + 500)`. A kernel computation shows that for 136 of the 500 classes these four
digits already contain a `0`, which settles those classes outright (about
27 percent of all `k`). The 364 remaining classes are split, in increasing order,
into H1 to H4.
-/

namespace OMA.R_oeis_a007377_R1_H2_R1

/-- The first 91 of the 364 classes mod 500 not settled by the last four decimal digits. -/
def H1 : Prop := ∀ k : ℕ, 10 ^ 9 < k → k % 500 ∈ ([0, 1, 13, 14, 15, 16, 18, 19, 20, 21, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38,
    39, 40, 41, 44, 45, 46, 47, 49, 50, 51, 54, 55, 56, 57, 58, 59, 60, 61, 64, 65, 66, 67, 68, 69,
    70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 84, 85, 86, 89, 90, 91, 92, 93, 94, 95, 98, 99,
    100, 107, 108, 109, 116, 118, 119, 120, 121, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133,
    134] : List ℕ) →
  0 ∈ Nat.digits 10 (2 ^ k)

/-- The second 91 of the 364 classes mod 500 not settled by the last four decimal digits. -/
def H2 : Prop := ∀ k : ℕ, 10 ^ 9 < k → k % 500 ∈ ([135, 136, 137, 139, 140, 141, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158,
    159, 160, 161, 164, 165, 168, 169, 170, 171, 172, 173, 174, 175, 176, 180, 181, 184, 185, 186,
    187, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 200, 201, 207, 208, 209, 213, 214, 215,
    216, 221, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240,
    241, 244, 245, 246, 247, 248, 249, 251, 252, 253, 254, 255, 256, 257, 258] : List ℕ) →
  0 ∈ Nat.digits 10 (2 ^ k)

/-- The third 91 of the 364 classes mod 500 not settled by the last four decimal digits. -/
def H3 : Prop := ∀ k : ℕ, 10 ^ 9 < k → k % 500 ∈ ([259, 260, 261, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 280,
    281, 285, 286, 287, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 307, 308,
    309, 313, 314, 315, 316, 318, 319, 320, 321, 324, 327, 328, 329, 330, 331, 332, 334, 335, 336,
    337, 338, 339, 340, 341, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357,
    358, 359, 360, 361, 364, 365, 366, 367, 368, 369, 370, 372, 373, 374, 375] : List ℕ) →
  0 ∈ Nat.digits 10 (2 ^ k)

/-- The fourth 91 of the 364 classes mod 500 not settled by the last four decimal digits. -/
def H4 : Prop := ∀ k : ℕ, 10 ^ 9 < k → k % 500 ∈ ([376, 377, 378, 380, 381, 384, 385, 386, 387, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398,
    399, 400, 401, 407, 408, 409, 413, 414, 415, 416, 418, 419, 420, 421, 424, 425, 426, 427, 428,
    429, 430, 431, 432, 433, 434, 437, 438, 439, 440, 441, 444, 445, 446, 447, 448, 449, 450, 451,
    452, 453, 454, 455, 456, 457, 458, 459, 461, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473,
    475, 476, 477, 478, 484, 485, 486, 487, 493, 494, 495, 496, 497, 498, 499] : List ℕ) →
  0 ∈ Nat.digits 10 (2 ^ k)

lemma zero_digit (i : ℕ) : ∀ x : ℕ, 10 ^ (i + 1) ≤ x → x / 10 ^ i % 10 = 0 →
    0 ∈ Nat.digits 10 x := by
  induction i with
  | zero =>
    intro x hx h
    have hx0 : 0 < x := by simp at hx; omega
    rw [Nat.digits_def' (by norm_num) hx0]
    simp only [pow_zero, Nat.div_one] at h
    rw [h]; exact List.mem_cons_self
  | succ i ih =>
    intro x hx h
    have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
    rw [Nat.digits_def' (by norm_num) hx0]
    apply List.mem_cons_of_mem
    apply ih (x / 10)
    · rw [Nat.le_div_iff_mul_le (by norm_num)]
      calc 10 ^ (i + 1) * 10 = 10 ^ (i + 1 + 1) := by ring
        _ ≤ x := hx
    · rw [Nat.div_div_eq_div_mul, ← pow_succ']
      exact h

lemma digit_mod (x i : ℕ) (hi : i < 4) : x / 10 ^ i % 10 = x % 10000 / 10 ^ i % 10 := by
  have hd : 10 ^ i * 10 ∣ 10000 := by
    rw [← pow_succ, show (10000 : ℕ) = 10 ^ 4 by norm_num]
    exact Nat.pow_dvd_pow 10 (by omega)
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (x % 10000),
    Nat.mod_mod_of_dvd x hd]

lemma pow_period : 2 ^ 500 ≡ 1 [MOD 625] := by
  unfold Nat.ModEq
  decide +kernel

lemma pow_mod_red (k : ℕ) (hk : 500 ≤ k) : 2 ^ k % 10000 = 2 ^ (k % 500 + 500) % 10000 := by
  obtain ⟨m, hm⟩ : ∃ m, k = (k % 500 + 500) + 500 * m := ⟨k / 500 - 1, by omega⟩
  have h2 : (2 ^ 500) ^ m ≡ 1 [MOD 625] := by simpa using pow_period.pow m
  have h3 : 2 ^ (k % 500 + 500) * (2 ^ 500) ^ m ≡ 2 ^ (k % 500 + 500) * 1
      [MOD 2 ^ (k % 500 + 500) * 625] := h2.mul_left' _
  have h4 : 10000 ∣ 2 ^ (k % 500 + 500) * 625 := by
    have h16 : 16 ∣ 2 ^ (k % 500 + 500) := by
      rw [show (16 : ℕ) = 2 ^ 4 by norm_num]
      exact Nat.pow_dvd_pow 2 (by omega)
    obtain ⟨u, hu⟩ := h16
    exact ⟨u, by rw [hu]; ring⟩
  have h5 := Nat.ModEq.of_dvd h4 h3
  rw [mul_one] at h5
  conv_lhs => rw [hm, pow_add, pow_mul]
  exact h5

set_option maxRecDepth 100000 in
lemma chk : (List.range 500).filter (fun c =>
    (List.range 4).all (fun i => 2 ^ (c + 500) % 10000 / 10 ^ i % 10 != 0)) =
    [0, 1, 13, 14, 15, 16, 18, 19, 20, 21, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38,
    39, 40, 41, 44, 45, 46, 47, 49, 50, 51, 54, 55, 56, 57, 58, 59, 60, 61, 64, 65, 66, 67, 68, 69,
    70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 84, 85, 86, 89, 90, 91, 92, 93, 94, 95, 98, 99,
    100, 107, 108, 109, 116, 118, 119, 120, 121, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133,
    134] ++
    [135, 136, 137, 139, 140, 141, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158,
    159, 160, 161, 164, 165, 168, 169, 170, 171, 172, 173, 174, 175, 176, 180, 181, 184, 185, 186,
    187, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 200, 201, 207, 208, 209, 213, 214, 215,
    216, 221, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240,
    241, 244, 245, 246, 247, 248, 249, 251, 252, 253, 254, 255, 256, 257, 258] ++
    [259, 260, 261, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 280,
    281, 285, 286, 287, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 307, 308,
    309, 313, 314, 315, 316, 318, 319, 320, 321, 324, 327, 328, 329, 330, 331, 332, 334, 335, 336,
    337, 338, 339, 340, 341, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357,
    358, 359, 360, 361, 364, 365, 366, 367, 368, 369, 370, 372, 373, 374, 375] ++
    [376, 377, 378, 380, 381, 384, 385, 386, 387, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398,
    399, 400, 401, 407, 408, 409, 413, 414, 415, 416, 418, 419, 420, 421, 424, 425, 426, 427, 428,
    429, 430, 431, 432, 433, 434, 437, 438, 439, 440, 441, 444, 445, 446, 447, 448, 449, 450, 451,
    452, 453, 454, 455, 456, 457, 458, 459, 461, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473,
    475, 476, 477, 478, 484, 485, 486, 487, 493, 494, 495, 496, 497, 498, 499] := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a007377_R1.H2 := by
  intro h1 h2 h3 h4 k hk
  by_cases hz : ∃ i, i < 4 ∧ 2 ^ (k % 500 + 500) % 10000 / 10 ^ i % 10 = 0
  · obtain ⟨i, hi, hz⟩ := hz
    apply zero_digit i (2 ^ k)
    · calc 10 ^ (i + 1) ≤ 10 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ 2 ^ 14 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    · rw [digit_mod _ i hi, pow_mod_red k (by omega)]
      exact hz
  · have hmem : k % 500 ∈ (List.range 500).filter (fun c =>
        (List.range 4).all (fun i => 2 ^ (c + 500) % 10000 / 10 ^ i % 10 != 0)) := by
      rw [List.mem_filter, List.mem_range]
      refine ⟨Nat.mod_lt _ (by norm_num), ?_⟩
      rw [List.all_eq_true]
      intro i hi
      rw [List.mem_range] at hi
      simpa [bne_iff_ne] using fun h => hz ⟨i, hi, h⟩
    rw [chk] at hmem
    rcases List.mem_append.mp hmem with hmem | m4
    · rcases List.mem_append.mp hmem with hmem | m3
      · rcases List.mem_append.mp hmem with m1 | m2
        · exact h1 k hk m1
        · exact h2 k hk m2
      · exact h3 k hk m3
    · exact h4 k hk m4

end OMA.R_oeis_a007377_R1_H2_R1
