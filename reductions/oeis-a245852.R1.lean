import OMAStatements.S_oeis_a245852

/-!
Reduction oeis-a245852.R1 of A245852 (zero-free powers of 8 are finite).

For `k ≥ 4` the last 4 decimal digits `8^k mod 10^4` depend only on `k mod 500`: the kernel
checks `8^(4 + 500) ≡ 8^4 (mod 10^4)`, and multiplying by `8^(k - 4)` gives the period for every
`k ≥ 4`. For `k > 27` we have `8^k ≥ 10^4`, so these 4 positions are genuine digits of `8^k`. A
kernel computation shows that for 136 of the 500 classes of `k mod 500` the last 4 digits already
contain a `0`, which settles those classes outright (about 27% of all `k`). The 364
remaining classes are split, in increasing order, into H1 to H4. Together they give that
every `8^k` with `k > 27` has a digit 0, so the zero-free powers of 8 lie among `8^0, ..., 8^27`.
-/

namespace OMA.R_oeis_a245852_R1

/-- The first quarter of the 364 classes mod 500 not settled by the last 4 digits. -/
def H1 : Prop := ∀ k : ℕ, 27 < k → k % 500 ∈ ([0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 30, 31, 33, 36, 40, 42, 43, 44, 45, 47, 49, 50, 51, 52, 53, 55, 56, 57, 58, 60, 62, 63, 64, 65, 66, 67, 69, 71, 72, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 95, 97, 98, 99, 100, 103, 105, 106, 107, 108, 109, 110, 112, 113, 115, 116, 117, 118, 119, 120, 122, 123, 124] : List ℕ) →
  0 ∈ Nat.digits 10 (8 ^ k)

/-- The second quarter of the 364 classes mod 500 not settled by the last 4 digits. -/
def H2 : Prop := ∀ k : ℕ, 27 < k → k % 500 ∈ ([125, 126, 127, 128, 129, 130, 131, 132, 133, 136, 138, 140, 142, 143, 144, 146, 147, 148, 149, 150, 151, 152, 153, 155, 156, 157, 159, 162, 165, 166, 167, 171, 172, 173, 175, 176, 177, 178, 179, 180, 182, 183, 185, 186, 187, 188, 189, 190, 191, 192, 195, 197, 198, 200, 203, 206, 207, 208, 209, 210, 211, 212, 213, 216, 217, 218, 219, 220, 223, 224, 225, 227, 228, 229, 230, 231, 232, 236, 238, 242, 243, 244, 245, 246, 247, 248, 249, 251, 252, 253, 255] : List ℕ) →
  0 ∈ Nat.digits 10 (8 ^ k)

/-- The third quarter of the 364 classes mod 500 not settled by the last 4 digits. -/
def H3 : Prop := ∀ k : ℕ, 27 < k → k % 500 ∈ ([256, 257, 258, 259, 260, 262, 263, 264, 265, 266, 267, 269, 271, 272, 273, 276, 277, 278, 279, 280, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 295, 297, 298, 299, 300, 303, 305, 306, 307, 308, 309, 310, 311, 313, 315, 316, 317, 318, 319, 322, 323, 324, 325, 326, 328, 329, 331, 332, 333, 338, 340, 342, 344, 345, 346, 347, 348, 349, 350, 352, 353, 355, 356, 357, 358, 359, 360, 362, 363, 364, 365, 366, 369, 372, 373, 375, 376, 377, 378, 379] : List ℕ) →
  0 ∈ Nat.digits 10 (8 ^ k)

/-- The fourth quarter of the 364 classes mod 500 not settled by the last 4 digits. -/
def H4 : Prop := ∀ k : ℕ, 27 < k → k % 500 ∈ ([380, 382, 383, 384, 385, 386, 387, 388, 390, 391, 392, 395, 397, 398, 399, 400, 403, 405, 407, 408, 409, 410, 411, 412, 413, 415, 416, 417, 418, 419, 420, 422, 423, 424, 425, 426, 427, 429, 430, 431, 432, 433, 436, 438, 440, 443, 444, 445, 446, 447, 448, 449, 450, 451, 452, 453, 455, 456, 458, 459, 460, 462, 463, 464, 465, 466, 467, 469, 471, 472, 473, 475, 476, 477, 478, 479, 480, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 495, 498, 499] : List ℕ) →
  0 ∈ Nat.digits 10 (8 ^ k)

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

lemma pow_period : 8 ^ (4 + 500) % 10 ^ 4 = 8 ^ 4 % 10 ^ 4 := by decide +kernel

lemma pow_step (a : ℕ) (ha : 4 ≤ a) : 8 ^ (a + 500) % 10 ^ 4 = 8 ^ a % 10 ^ 4 := by
  obtain ⟨c, rfl⟩ : ∃ c, a = 4 + c := ⟨a - 4, by omega⟩
  rw [show 4 + c + 500 = (4 + 500) + c by ring, pow_add, Nat.mul_mod, pow_period,
    ← Nat.mul_mod, ← pow_add]

lemma pow_iter (a q : ℕ) (ha : 4 ≤ a) : 8 ^ (a + 500 * q) % 10 ^ 4 = 8 ^ a % 10 ^ 4 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show a + 500 * (q + 1) = (a + 500 * q) + 500 by ring, pow_step _ (by omega), ih]

lemma pow_mod_red (k : ℕ) (hk : 4 ≤ k) :
    8 ^ k % 10 ^ 4 = 8 ^ (500 + k % 500) % 10 ^ 4 := by
  rw [← pow_step k hk, show k + 500 = (500 + k % 500) + 500 * (k / 500) by omega,
    pow_iter _ _ (by omega)]

set_option maxRecDepth 100000 in
lemma chk : (List.range 500).filter (fun c =>
    !((List.range 4).any (fun i => 8 ^ (500 + c) % 10 ^ 4 / 10 ^ i % 10 == 0))) =
    ([0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 30, 31, 33, 36, 40, 42, 43, 44, 45, 47, 49, 50, 51, 52, 53, 55, 56, 57, 58, 60, 62, 63, 64, 65, 66, 67, 69, 71, 72, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 95, 97, 98, 99, 100, 103, 105, 106, 107, 108, 109, 110, 112, 113, 115, 116, 117, 118, 119, 120, 122, 123, 124] : List ℕ) ++ ([125, 126, 127, 128, 129, 130, 131, 132, 133, 136, 138, 140, 142, 143, 144, 146, 147, 148, 149, 150, 151, 152, 153, 155, 156, 157, 159, 162, 165, 166, 167, 171, 172, 173, 175, 176, 177, 178, 179, 180, 182, 183, 185, 186, 187, 188, 189, 190, 191, 192, 195, 197, 198, 200, 203, 206, 207, 208, 209, 210, 211, 212, 213, 216, 217, 218, 219, 220, 223, 224, 225, 227, 228, 229, 230, 231, 232, 236, 238, 242, 243, 244, 245, 246, 247, 248, 249, 251, 252, 253, 255] : List ℕ) ++
    ([256, 257, 258, 259, 260, 262, 263, 264, 265, 266, 267, 269, 271, 272, 273, 276, 277, 278, 279, 280, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 295, 297, 298, 299, 300, 303, 305, 306, 307, 308, 309, 310, 311, 313, 315, 316, 317, 318, 319, 322, 323, 324, 325, 326, 328, 329, 331, 332, 333, 338, 340, 342, 344, 345, 346, 347, 348, 349, 350, 352, 353, 355, 356, 357, 358, 359, 360, 362, 363, 364, 365, 366, 369, 372, 373, 375, 376, 377, 378, 379] : List ℕ) ++ ([380, 382, 383, 384, 385, 386, 387, 388, 390, 391, 392, 395, 397, 398, 399, 400, 403, 405, 407, 408, 409, 410, 411, 412, 413, 415, 416, 417, 418, 419, 420, 422, 423, 424, 425, 426, 427, 429, 430, 431, 432, 433, 436, 438, 440, 443, 444, 445, 446, 447, 448, 449, 450, 451, 452, 453, 455, 456, 458, 459, 460, 462, 463, 464, 465, 466, 467, 469, 471, 472, 473, 475, 476, 477, 478, 479, 480, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 495, 498, 499] : List ℕ) := by
  decide +kernel

lemma core (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) :
    ∀ k : ℕ, 27 < k → 0 ∈ Nat.digits 10 (8 ^ k) := by
  intro k hk
  by_cases c1 : k % 500 ∈ ([0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 30, 31, 33, 36, 40, 42, 43, 44, 45, 47, 49, 50, 51, 52, 53, 55, 56, 57, 58, 60, 62, 63, 64, 65, 66, 67, 69, 71, 72, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 95, 97, 98, 99, 100, 103, 105, 106, 107, 108, 109, 110, 112, 113, 115, 116, 117, 118, 119, 120, 122, 123, 124] : List ℕ)
  · exact h1 k hk c1
  by_cases c2 : k % 500 ∈ ([125, 126, 127, 128, 129, 130, 131, 132, 133, 136, 138, 140, 142, 143, 144, 146, 147, 148, 149, 150, 151, 152, 153, 155, 156, 157, 159, 162, 165, 166, 167, 171, 172, 173, 175, 176, 177, 178, 179, 180, 182, 183, 185, 186, 187, 188, 189, 190, 191, 192, 195, 197, 198, 200, 203, 206, 207, 208, 209, 210, 211, 212, 213, 216, 217, 218, 219, 220, 223, 224, 225, 227, 228, 229, 230, 231, 232, 236, 238, 242, 243, 244, 245, 246, 247, 248, 249, 251, 252, 253, 255] : List ℕ)
  · exact h2 k hk c2
  by_cases c3 : k % 500 ∈ ([256, 257, 258, 259, 260, 262, 263, 264, 265, 266, 267, 269, 271, 272, 273, 276, 277, 278, 279, 280, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 295, 297, 298, 299, 300, 303, 305, 306, 307, 308, 309, 310, 311, 313, 315, 316, 317, 318, 319, 322, 323, 324, 325, 326, 328, 329, 331, 332, 333, 338, 340, 342, 344, 345, 346, 347, 348, 349, 350, 352, 353, 355, 356, 357, 358, 359, 360, 362, 363, 364, 365, 366, 369, 372, 373, 375, 376, 377, 378, 379] : List ℕ)
  · exact h3 k hk c3
  by_cases c4 : k % 500 ∈ ([380, 382, 383, 384, 385, 386, 387, 388, 390, 391, 392, 395, 397, 398, 399, 400, 403, 405, 407, 408, 409, 410, 411, 412, 413, 415, 416, 417, 418, 419, 420, 422, 423, 424, 425, 426, 427, 429, 430, 431, 432, 433, 436, 438, 440, 443, 444, 445, 446, 447, 448, 449, 450, 451, 452, 453, 455, 456, 458, 459, 460, 462, 463, 464, 465, 466, 467, 469, 471, 472, 473, 475, 476, 477, 478, 479, 480, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 495, 498, 499] : List ℕ)
  · exact h4 k hk c4
  have hm : k % 500 ∉ (List.range 500).filter (fun c =>
      !((List.range 4).any (fun i => 8 ^ (500 + c) % 10 ^ 4 / 10 ^ i % 10 == 0))) := by
    rw [chk]
    intro hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_append.mp hx with hx | hx
        · exact c1 hx
        · exact c2 hx
      · exact c3 hx
    · exact c4 hx
  have hany : (List.range 4).any (fun i => 8 ^ (500 + k % 500) % 10 ^ 4 / 10 ^ i % 10 == 0) =
      true := by
    by_contra hx
    exact hm (List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ (by norm_num)), by simpa using hx⟩)
  rw [List.any_eq_true] at hany
  obtain ⟨i, hi, hz⟩ := hany
  rw [List.mem_range] at hi
  rw [beq_iff_eq] at hz
  apply digit_mem i (8 ^ k)
  · calc 10 ^ (i + 1) ≤ 10 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ 8 ^ 28 := by norm_num
      _ ≤ 8 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  · rw [digit_mod _ i hi, pow_mod_red k (by omega)]
    exact hz

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a245852.main := by
  intro h1 h2 h3 h4
  apply Set.Finite.subset ((Set.finite_Iic 27).image (fun k : ℕ => 8 ^ k))
  rintro m ⟨⟨k, rfl⟩, hz⟩
  refine ⟨k, ?_, rfl⟩
  by_contra hk
  exact hz (core h1 h2 h3 h4 k (by simp at hk; omega))

end OMA.R_oeis_a245852_R1
