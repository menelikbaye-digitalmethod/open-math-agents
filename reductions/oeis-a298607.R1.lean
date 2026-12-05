import OMAStatements.S_oeis_a298607

/-!
Reduction oeis-a298607.R1 of A298607 (zero-free powers of 2 are finite).

For `k ≥ 4` the last 4 decimal digits `2^k mod 10^4` depend only on `k mod 500`: the kernel
checks `2^(4 + 500) ≡ 2^4 (mod 10^4)`, and multiplying by `2^(k - 4)` gives the period for every
`k ≥ 4`. For `k > 86` we have `2^k ≥ 10^4`, so these 4 positions are genuine digits of `2^k`. A
kernel computation shows that for 136 of the 500 classes of `k mod 500` the last 4 digits already
contain a `0`, which settles those classes outright (about 27% of all `k`). The 364
remaining classes are split, in increasing order, into H1 to H4. Together they give that
every `2^k` with `k > 86` has a digit 0, so the zero-free powers of 2 lie among `2^0, ..., 2^86`.
-/

namespace OMA.R_oeis_a298607_R1

/-- The first quarter of the 364 classes mod 500 not settled by the last 4 digits. -/
def H1 : Prop := ∀ k : ℕ, 86 < k → k % 500 ∈ ([0, 1, 13, 14, 15, 16, 18, 19, 20, 21, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 44, 45, 46, 47, 49, 50, 51, 54, 55, 56, 57, 58, 59, 60, 61, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 84, 85, 86, 89, 90, 91, 92, 93, 94, 95, 98, 99, 100, 107, 108, 109, 116, 118, 119, 120, 121, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] : List ℕ) →
  0 ∈ Nat.digits 10 (2 ^ k)

/-- The second quarter of the 364 classes mod 500 not settled by the last 4 digits. -/
def H2 : Prop := ∀ k : ℕ, 86 < k → k % 500 ∈ ([135, 136, 137, 139, 140, 141, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 164, 165, 168, 169, 170, 171, 172, 173, 174, 175, 176, 180, 181, 184, 185, 186, 187, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 200, 201, 207, 208, 209, 213, 214, 215, 216, 221, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 244, 245, 246, 247, 248, 249, 251, 252, 253, 254, 255, 256, 257, 258] : List ℕ) →
  0 ∈ Nat.digits 10 (2 ^ k)

/-- The third quarter of the 364 classes mod 500 not settled by the last 4 digits. -/
def H3 : Prop := ∀ k : ℕ, 86 < k → k % 500 ∈ ([259, 260, 261, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 280, 281, 285, 286, 287, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 307, 308, 309, 313, 314, 315, 316, 318, 319, 320, 321, 324, 327, 328, 329, 330, 331, 332, 334, 335, 336, 337, 338, 339, 340, 341, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 364, 365, 366, 367, 368, 369, 370, 372, 373, 374, 375] : List ℕ) →
  0 ∈ Nat.digits 10 (2 ^ k)

/-- The fourth quarter of the 364 classes mod 500 not settled by the last 4 digits. -/
def H4 : Prop := ∀ k : ℕ, 86 < k → k % 500 ∈ ([376, 377, 378, 380, 381, 384, 385, 386, 387, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 401, 407, 408, 409, 413, 414, 415, 416, 418, 419, 420, 421, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 437, 438, 439, 440, 441, 444, 445, 446, 447, 448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 461, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 475, 476, 477, 478, 484, 485, 486, 487, 493, 494, 495, 496, 497, 498, 499] : List ℕ) →
  0 ∈ Nat.digits 10 (2 ^ k)

lemma digit_mem (i : ℕ) : ∀ x : ℕ, 10 ^ (i + 1) ≤ x → x / 10 ^ i % 10 = 0 → 0 ∈ Nat.digits 10 x := by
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

lemma digit_mod (x i : ℕ) (hi : i < 4) : x / 10 ^ i % 10 = x % 10 ^ 4 / 10 ^ i % 10 := by
  have hd : 10 ^ i * 10 ∣ 10 ^ 4 := by
    rw [← pow_succ]
    exact Nat.pow_dvd_pow 10 (by omega)
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (x % 10 ^ 4),
    Nat.mod_mod_of_dvd x hd]

lemma pow_period : 2 ^ (4 + 500) % 10 ^ 4 = 2 ^ 4 % 10 ^ 4 := by decide +kernel

lemma pow_step (a : ℕ) (ha : 4 ≤ a) : 2 ^ (a + 500) % 10 ^ 4 = 2 ^ a % 10 ^ 4 := by
  obtain ⟨c, rfl⟩ : ∃ c, a = 4 + c := ⟨a - 4, by omega⟩
  rw [show 4 + c + 500 = (4 + 500) + c by ring, pow_add, Nat.mul_mod, pow_period,
    ← Nat.mul_mod, ← pow_add]

lemma pow_iter (a q : ℕ) (ha : 4 ≤ a) : 2 ^ (a + 500 * q) % 10 ^ 4 = 2 ^ a % 10 ^ 4 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show a + 500 * (q + 1) = (a + 500 * q) + 500 by ring, pow_step _ (by omega), ih]

lemma pow_mod_red (k : ℕ) (hk : 4 ≤ k) :
    2 ^ k % 10 ^ 4 = 2 ^ (500 + k % 500) % 10 ^ 4 := by
  rw [← pow_step k hk, show k + 500 = (500 + k % 500) + 500 * (k / 500) by omega,
    pow_iter _ _ (by omega)]

set_option maxRecDepth 100000 in
lemma chk : (List.range 500).filter (fun c =>
    !((List.range 4).any (fun i => 2 ^ (500 + c) % 10 ^ 4 / 10 ^ i % 10 == 0))) =
    ([0, 1, 13, 14, 15, 16, 18, 19, 20, 21, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 44, 45, 46, 47, 49, 50, 51, 54, 55, 56, 57, 58, 59, 60, 61, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 84, 85, 86, 89, 90, 91, 92, 93, 94, 95, 98, 99, 100, 107, 108, 109, 116, 118, 119, 120, 121, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] : List ℕ) ++ ([135, 136, 137, 139, 140, 141, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 164, 165, 168, 169, 170, 171, 172, 173, 174, 175, 176, 180, 181, 184, 185, 186, 187, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 200, 201, 207, 208, 209, 213, 214, 215, 216, 221, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 244, 245, 246, 247, 248, 249, 251, 252, 253, 254, 255, 256, 257, 258] : List ℕ) ++
    ([259, 260, 261, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 280, 281, 285, 286, 287, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 307, 308, 309, 313, 314, 315, 316, 318, 319, 320, 321, 324, 327, 328, 329, 330, 331, 332, 334, 335, 336, 337, 338, 339, 340, 341, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 364, 365, 366, 367, 368, 369, 370, 372, 373, 374, 375] : List ℕ) ++ ([376, 377, 378, 380, 381, 384, 385, 386, 387, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 401, 407, 408, 409, 413, 414, 415, 416, 418, 419, 420, 421, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 437, 438, 439, 440, 441, 444, 445, 446, 447, 448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 461, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 475, 476, 477, 478, 484, 485, 486, 487, 493, 494, 495, 496, 497, 498, 499] : List ℕ) := by
  decide +kernel

lemma core (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) :
    ∀ k : ℕ, 86 < k → 0 ∈ Nat.digits 10 (2 ^ k) := by
  intro k hk
  by_cases c1 : k % 500 ∈ ([0, 1, 13, 14, 15, 16, 18, 19, 20, 21, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 44, 45, 46, 47, 49, 50, 51, 54, 55, 56, 57, 58, 59, 60, 61, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 84, 85, 86, 89, 90, 91, 92, 93, 94, 95, 98, 99, 100, 107, 108, 109, 116, 118, 119, 120, 121, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] : List ℕ)
  · exact h1 k hk c1
  by_cases c2 : k % 500 ∈ ([135, 136, 137, 139, 140, 141, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 164, 165, 168, 169, 170, 171, 172, 173, 174, 175, 176, 180, 181, 184, 185, 186, 187, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 200, 201, 207, 208, 209, 213, 214, 215, 216, 221, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 244, 245, 246, 247, 248, 249, 251, 252, 253, 254, 255, 256, 257, 258] : List ℕ)
  · exact h2 k hk c2
  by_cases c3 : k % 500 ∈ ([259, 260, 261, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 280, 281, 285, 286, 287, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 307, 308, 309, 313, 314, 315, 316, 318, 319, 320, 321, 324, 327, 328, 329, 330, 331, 332, 334, 335, 336, 337, 338, 339, 340, 341, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 364, 365, 366, 367, 368, 369, 370, 372, 373, 374, 375] : List ℕ)
  · exact h3 k hk c3
  by_cases c4 : k % 500 ∈ ([376, 377, 378, 380, 381, 384, 385, 386, 387, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 401, 407, 408, 409, 413, 414, 415, 416, 418, 419, 420, 421, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 437, 438, 439, 440, 441, 444, 445, 446, 447, 448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 461, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 475, 476, 477, 478, 484, 485, 486, 487, 493, 494, 495, 496, 497, 498, 499] : List ℕ)
  · exact h4 k hk c4
  have hm : k % 500 ∉ (List.range 500).filter (fun c =>
      !((List.range 4).any (fun i => 2 ^ (500 + c) % 10 ^ 4 / 10 ^ i % 10 == 0))) := by
    rw [chk]
    intro hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_append.mp hx with hx | hx
        · exact c1 hx
        · exact c2 hx
      · exact c3 hx
    · exact c4 hx
  have hany : (List.range 4).any (fun i => 2 ^ (500 + k % 500) % 10 ^ 4 / 10 ^ i % 10 == 0) =
      true := by
    by_contra hx
    exact hm (List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ (by norm_num)), by simpa using hx⟩)
  rw [List.any_eq_true] at hany
  obtain ⟨i, hi, hz⟩ := hany
  rw [List.mem_range] at hi
  rw [beq_iff_eq] at hz
  apply digit_mem i (2 ^ k)
  · calc 10 ^ (i + 1) ≤ 10 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ 2 ^ 87 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  · rw [digit_mod _ i hi, pow_mod_red k (by omega)]
    exact hz

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a298607.main := by
  intro h1 h2 h3 h4
  apply Set.Finite.subset ((Set.finite_Iic 86).image (fun k : ℕ => 2 ^ k))
  rintro m ⟨⟨k, rfl⟩, hz⟩
  refine ⟨k, ?_, rfl⟩
  by_contra hk
  exact hz (core h1 h2 h3 h4 k (by simp at hk; omega))

end OMA.R_oeis_a298607_R1
