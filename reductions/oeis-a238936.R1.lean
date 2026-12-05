import OMAStatements.S_oeis_a238936

/-!
Reduction oeis-a238936.R1 of A238936 (zero-free powers of 6).

For `k ≥ 4` the last 4 decimal digits `6^k mod 10^4` depend only on `k mod 500`: the kernel
checks `6^(4 + 500) ≡ 6^4 (mod 10^4)`, and multiplying by `6^(k - 4)` gives the period for every
`k ≥ 4`. For `k > 44` we have `6^k ≥ 10^4`, so these 4 positions are genuine digits of `6^k`. A
kernel computation shows that for 104 of the 500 classes of `k mod 500` the last 4 digits already
contain a `0`, which settles those classes outright (about 21% of all `k`). The 396
remaining classes are split, in increasing order, into H1 to H4. The exponents `k <= 44` are
settled by a kernel computation that exhibits a digit 0 for every `k` outside the list, and the
14 listed powers are checked zero-free with norm_num.
-/

namespace OMA.R_oeis_a238936_R1

/-- The first quarter of the 396 classes mod 500 not settled by the last 4 digits. -/
def H1 : Prop := ∀ k : ℕ, 44 < k → k % 500 ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 37, 40, 41, 42, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 57, 58, 59, 62, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 115, 116, 117, 118, 119, 121, 122, 124] : List ℕ) →
  0 ∈ Nat.digits 10 (6 ^ k)

/-- The second quarter of the 396 classes mod 500 not settled by the last 4 digits. -/
def H2 : Prop := ∀ k : ℕ, 44 < k → k % 500 ∈ ([125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 137, 140, 141, 142, 143, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 162, 165, 166, 167, 169, 170, 171, 172, 173, 174, 175, 177, 178, 179, 180, 182, 183, 184, 187, 190, 191, 192, 193, 194, 195, 196, 197, 198, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 212, 216, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 240, 241, 242, 243, 244, 246, 247, 249] : List ℕ) →
  0 ∈ Nat.digits 10 (6 ^ k)

/-- The third quarter of the 396 classes mod 500 not settled by the last 4 digits. -/
def H3 : Prop := ∀ k : ℕ, 44 < k → k % 500 ∈ ([250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 262, 265, 266, 267, 268, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 287, 290, 291, 292, 294, 295, 296, 297, 298, 299, 300, 302, 303, 304, 305, 307, 308, 309, 312, 315, 316, 317, 318, 319, 320, 321, 322, 323, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 337, 341, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 365, 366, 367, 368, 369, 371, 372, 374] : List ℕ) →
  0 ∈ Nat.digits 10 (6 ^ k)

/-- The fourth quarter of the 396 classes mod 500 not settled by the last 4 digits. -/
def H4 : Prop := ∀ k : ℕ, 44 < k → k % 500 ∈ ([375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 387, 390, 391, 392, 393, 395, 396, 397, 398, 399, 400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 412, 415, 416, 417, 419, 420, 421, 422, 423, 424, 425, 427, 428, 429, 430, 432, 433, 434, 437, 440, 441, 442, 443, 444, 445, 446, 447, 448, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 462, 466, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 490, 491, 492, 493, 494, 496, 497, 499] : List ℕ) →
  0 ∈ Nat.digits 10 (6 ^ k)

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

lemma pow_period : 6 ^ (4 + 500) % 10 ^ 4 = 6 ^ 4 % 10 ^ 4 := by decide +kernel

lemma pow_step (a : ℕ) (ha : 4 ≤ a) : 6 ^ (a + 500) % 10 ^ 4 = 6 ^ a % 10 ^ 4 := by
  obtain ⟨c, rfl⟩ : ∃ c, a = 4 + c := ⟨a - 4, by omega⟩
  rw [show 4 + c + 500 = (4 + 500) + c by ring, pow_add, Nat.mul_mod, pow_period,
    ← Nat.mul_mod, ← pow_add]

lemma pow_iter (a q : ℕ) (ha : 4 ≤ a) : 6 ^ (a + 500 * q) % 10 ^ 4 = 6 ^ a % 10 ^ 4 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show a + 500 * (q + 1) = (a + 500 * q) + 500 by ring, pow_step _ (by omega), ih]

lemma pow_mod_red (k : ℕ) (hk : 4 ≤ k) :
    6 ^ k % 10 ^ 4 = 6 ^ (500 + k % 500) % 10 ^ 4 := by
  rw [← pow_step k hk, show k + 500 = (500 + k % 500) + 500 * (k / 500) by omega,
    pow_iter _ _ (by omega)]

set_option maxRecDepth 100000 in
lemma chk : (List.range 500).filter (fun c =>
    !((List.range 4).any (fun i => 6 ^ (500 + c) % 10 ^ 4 / 10 ^ i % 10 == 0))) =
    ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 37, 40, 41, 42, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 57, 58, 59, 62, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 115, 116, 117, 118, 119, 121, 122, 124] : List ℕ) ++ ([125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 137, 140, 141, 142, 143, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 162, 165, 166, 167, 169, 170, 171, 172, 173, 174, 175, 177, 178, 179, 180, 182, 183, 184, 187, 190, 191, 192, 193, 194, 195, 196, 197, 198, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 212, 216, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 240, 241, 242, 243, 244, 246, 247, 249] : List ℕ) ++
    ([250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 262, 265, 266, 267, 268, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 287, 290, 291, 292, 294, 295, 296, 297, 298, 299, 300, 302, 303, 304, 305, 307, 308, 309, 312, 315, 316, 317, 318, 319, 320, 321, 322, 323, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 337, 341, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 365, 366, 367, 368, 369, 371, 372, 374] : List ℕ) ++ ([375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 387, 390, 391, 392, 393, 395, 396, 397, 398, 399, 400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 412, 415, 416, 417, 419, 420, 421, 422, 423, 424, 425, 427, 428, 429, 430, 432, 433, 434, 437, 440, 441, 442, 443, 444, 445, 446, 447, 448, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 462, 466, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 490, 491, 492, 493, 494, 496, 497, 499] : List ℕ) := by
  decide +kernel

lemma core (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) :
    ∀ k : ℕ, 44 < k → 0 ∈ Nat.digits 10 (6 ^ k) := by
  intro k hk
  by_cases c1 : k % 500 ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 37, 40, 41, 42, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 57, 58, 59, 62, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 115, 116, 117, 118, 119, 121, 122, 124] : List ℕ)
  · exact h1 k hk c1
  by_cases c2 : k % 500 ∈ ([125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 137, 140, 141, 142, 143, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 162, 165, 166, 167, 169, 170, 171, 172, 173, 174, 175, 177, 178, 179, 180, 182, 183, 184, 187, 190, 191, 192, 193, 194, 195, 196, 197, 198, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 212, 216, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 240, 241, 242, 243, 244, 246, 247, 249] : List ℕ)
  · exact h2 k hk c2
  by_cases c3 : k % 500 ∈ ([250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 262, 265, 266, 267, 268, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 287, 290, 291, 292, 294, 295, 296, 297, 298, 299, 300, 302, 303, 304, 305, 307, 308, 309, 312, 315, 316, 317, 318, 319, 320, 321, 322, 323, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 337, 341, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 365, 366, 367, 368, 369, 371, 372, 374] : List ℕ)
  · exact h3 k hk c3
  by_cases c4 : k % 500 ∈ ([375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 387, 390, 391, 392, 393, 395, 396, 397, 398, 399, 400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 412, 415, 416, 417, 419, 420, 421, 422, 423, 424, 425, 427, 428, 429, 430, 432, 433, 434, 437, 440, 441, 442, 443, 444, 445, 446, 447, 448, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 462, 466, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 490, 491, 492, 493, 494, 496, 497, 499] : List ℕ)
  · exact h4 k hk c4
  have hm : k % 500 ∉ (List.range 500).filter (fun c =>
      !((List.range 4).any (fun i => 6 ^ (500 + c) % 10 ^ 4 / 10 ^ i % 10 == 0))) := by
    rw [chk]
    intro hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_append.mp hx with hx | hx
        · exact c1 hx
        · exact c2 hx
      · exact c3 hx
    · exact c4 hx
  have hany : (List.range 4).any (fun i => 6 ^ (500 + k % 500) % 10 ^ 4 / 10 ^ i % 10 == 0) =
      true := by
    by_contra hx
    exact hm (List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ (by norm_num)), by simpa using hx⟩)
  rw [List.any_eq_true] at hany
  obtain ⟨i, hi, hz⟩ := hany
  rw [List.mem_range] at hi
  rw [beq_iff_eq] at hz
  apply digit_mem i (6 ^ k)
  · calc 10 ^ (i + 1) ≤ 10 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ 6 ^ 45 := by norm_num
      _ ≤ 6 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  · rw [digit_mod _ i hi, pow_mod_red k (by omega)]
    exact hz

set_option maxRecDepth 100000 in
lemma small_chk : (List.range 45).all (fun k => ([0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 17, 24, 29, 44] : List ℕ).contains k ||
    (List.range 36).any (fun i => decide (10 ^ (i + 1) ≤ 6 ^ k) && 6 ^ k / 10 ^ i % 10 == 0)) =
    true := by
  decide +kernel

lemma small (k : ℕ) (hk : k ≤ 44) (hz : 0 ∉ Nat.digits 10 (6 ^ k)) :
    k ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 17, 24, 29, 44] : List ℕ) := by
  have h := List.all_eq_true.mp small_chk k (List.mem_range.mpr (by omega))
  rcases Bool.or_eq_true_iff.mp h with h | h
  · simpa using h
  · exfalso
    obtain ⟨i, -, hi⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hi
    exact hz (digit_mem i _ hi.1 hi.2)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a238936.main := by
  intro h1 h2 h3 h4
  ext m
  constructor
  · rintro ⟨⟨k, rfl⟩, hz⟩
    refine ⟨k, ?_, rfl⟩
    have hk : k ≤ 44 := by
      by_contra hk
      exact hz (core h1 h2 h3 h4 k (by omega))
    have := small k hk hz
    simpa using this
  · rintro ⟨k, hk, rfl⟩
    refine ⟨⟨k, rfl⟩, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

end OMA.R_oeis_a238936_R1
