import OMAStatements.S_oeis_a252482

/-!
Reduction oeis-a252482.R1 of A252482 (only finitely many `12^n` have no decimal digit `0`).
The largest known zeroless exponent is 26, and finiteness follows from the tail statement that
`12^n` has a decimal digit `0` for every `n > 26`, which is reduced as follows.

For `n ≥ 4` the last 4 decimal digits `12^n mod 10^4` depend only on `n mod 500`: the kernel
checks `12^(4 + 500) ≡ 12^4 (mod 10^4)`, and multiplying by `12^(n - 4)` gives the period for every
`n ≥ 4`. For `n > 26` we have `12^n ≥ 10^4`, so these 4 positions are genuine digits of `12^n`. A
kernel computation shows that for 136 of the 500 classes of `n mod 500` the last 4 digits already
contain a `0`, which settles those classes outright (about 27% of all `n`). The 364
remaining classes are split, in increasing order, into H1 to H4.
-/

namespace OMA.R_oeis_a252482_R1

/-- The first quarter of the 364 classes mod 500 not settled by the last 4 digits. -/
def H1 : Prop := ∀ n : ℕ, 26 < n → n % 500 ∈ ([0, 1, 3, 5, 6, 8, 10, 12, 14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 26, 29, 30, 35, 36, 37, 39, 40, 41, 42, 43, 44, 46, 48, 49, 50, 51, 52, 53, 54, 55, 57, 59, 60, 61, 62, 63, 64, 65, 66, 69, 70, 71, 72, 73, 74, 75, 77, 81, 82, 83, 84, 85, 86, 88, 89, 91, 92, 93, 94, 95, 96, 97, 99, 100, 102, 103, 104, 105, 106, 108, 109, 111, 112, 114, 115, 117, 119, 120, 121, 122, 123, 124] : List ℕ) →
  0 ∈ Nat.digits 10 (12 ^ n)

/-- The second quarter of the 364 classes mod 500 not settled by the last 4 digits. -/
def H2 : Prop := ∀ n : ℕ, 26 < n → n % 500 ∈ ([125, 126, 128, 129, 130, 133, 135, 136, 137, 139, 140, 141, 142, 144, 146, 148, 149, 150, 151, 152, 154, 155, 159, 160, 161, 162, 163, 164, 165, 166, 169, 170, 171, 172, 173, 174, 175, 176, 177, 180, 181, 182, 183, 184, 185, 186, 191, 192, 193, 194, 195, 196, 197, 199, 200, 201, 202, 203, 204, 205, 206, 208, 209, 210, 211, 212, 216, 217, 221, 222, 223, 224, 225, 226, 228, 229, 230, 233, 236, 239, 240, 241, 242, 243, 246, 248, 249, 251, 252, 253, 254] : List ℕ) →
  0 ∈ Nat.digits 10 (12 ^ n)

/-- The third quarter of the 364 classes mod 500 not settled by the last 4 digits. -/
def H3 : Prop := ∀ n : ℕ, 26 < n → n % 500 ∈ ([255, 257, 259, 260, 261, 262, 264, 265, 266, 269, 270, 271, 272, 273, 274, 275, 276, 277, 280, 281, 282, 283, 284, 285, 286, 288, 289, 292, 293, 294, 295, 296, 297, 299, 300, 301, 302, 303, 304, 305, 306, 308, 309, 310, 311, 314, 315, 316, 319, 320, 322, 323, 324, 325, 326, 328, 329, 330, 333, 335, 336, 337, 339, 340, 341, 342, 343, 344, 346, 348, 349, 350, 351, 352, 353, 354, 355, 357, 359, 360, 361, 362, 363, 364, 365, 366, 369, 370, 371, 373, 374] : List ℕ) →
  0 ∈ Nat.digits 10 (12 ^ n)

/-- The fourth quarter of the 364 classes mod 500 not settled by the last 4 digits. -/
def H4 : Prop := ∀ n : ℕ, 26 < n → n % 500 ∈ ([375, 376, 377, 380, 383, 384, 385, 386, 388, 389, 391, 392, 393, 394, 395, 396, 397, 400, 401, 402, 403, 404, 406, 408, 409, 410, 411, 412, 414, 415, 416, 417, 419, 420, 421, 422, 423, 424, 426, 428, 429, 430, 433, 435, 436, 437, 439, 441, 443, 444, 448, 449, 450, 451, 452, 453, 454, 455, 457, 459, 460, 461, 462, 463, 464, 465, 466, 469, 470, 471, 472, 473, 475, 476, 477, 480, 481, 482, 483, 484, 485, 488, 489, 491, 492, 493, 494, 495, 496, 497, 499] : List ℕ) →
  0 ∈ Nat.digits 10 (12 ^ n)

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

lemma pow_period : 12 ^ (4 + 500) % 10 ^ 4 = 12 ^ 4 % 10 ^ 4 := by decide +kernel

lemma pow_step (a : ℕ) (ha : 4 ≤ a) : 12 ^ (a + 500) % 10 ^ 4 = 12 ^ a % 10 ^ 4 := by
  obtain ⟨c, rfl⟩ : ∃ c, a = 4 + c := ⟨a - 4, by omega⟩
  rw [show 4 + c + 500 = (4 + 500) + c by ring, pow_add, Nat.mul_mod, pow_period,
    ← Nat.mul_mod, ← pow_add]

lemma pow_iter (a q : ℕ) (ha : 4 ≤ a) : 12 ^ (a + 500 * q) % 10 ^ 4 = 12 ^ a % 10 ^ 4 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show a + 500 * (q + 1) = (a + 500 * q) + 500 by ring, pow_step _ (by omega), ih]

lemma pow_mod_red (n : ℕ) (hk : 4 ≤ n) :
    12 ^ n % 10 ^ 4 = 12 ^ (500 + n % 500) % 10 ^ 4 := by
  rw [← pow_step n hk, show n + 500 = (500 + n % 500) + 500 * (n / 500) by omega,
    pow_iter _ _ (by omega)]

set_option maxRecDepth 100000 in
lemma chk : (List.range 500).filter (fun c =>
    !((List.range 4).any (fun i => 12 ^ (500 + c) % 10 ^ 4 / 10 ^ i % 10 == 0))) =
    ([0, 1, 3, 5, 6, 8, 10, 12, 14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 26, 29, 30, 35, 36, 37, 39, 40, 41, 42, 43, 44, 46, 48, 49, 50, 51, 52, 53, 54, 55, 57, 59, 60, 61, 62, 63, 64, 65, 66, 69, 70, 71, 72, 73, 74, 75, 77, 81, 82, 83, 84, 85, 86, 88, 89, 91, 92, 93, 94, 95, 96, 97, 99, 100, 102, 103, 104, 105, 106, 108, 109, 111, 112, 114, 115, 117, 119, 120, 121, 122, 123, 124] : List ℕ) ++ ([125, 126, 128, 129, 130, 133, 135, 136, 137, 139, 140, 141, 142, 144, 146, 148, 149, 150, 151, 152, 154, 155, 159, 160, 161, 162, 163, 164, 165, 166, 169, 170, 171, 172, 173, 174, 175, 176, 177, 180, 181, 182, 183, 184, 185, 186, 191, 192, 193, 194, 195, 196, 197, 199, 200, 201, 202, 203, 204, 205, 206, 208, 209, 210, 211, 212, 216, 217, 221, 222, 223, 224, 225, 226, 228, 229, 230, 233, 236, 239, 240, 241, 242, 243, 246, 248, 249, 251, 252, 253, 254] : List ℕ) ++
    ([255, 257, 259, 260, 261, 262, 264, 265, 266, 269, 270, 271, 272, 273, 274, 275, 276, 277, 280, 281, 282, 283, 284, 285, 286, 288, 289, 292, 293, 294, 295, 296, 297, 299, 300, 301, 302, 303, 304, 305, 306, 308, 309, 310, 311, 314, 315, 316, 319, 320, 322, 323, 324, 325, 326, 328, 329, 330, 333, 335, 336, 337, 339, 340, 341, 342, 343, 344, 346, 348, 349, 350, 351, 352, 353, 354, 355, 357, 359, 360, 361, 362, 363, 364, 365, 366, 369, 370, 371, 373, 374] : List ℕ) ++ ([375, 376, 377, 380, 383, 384, 385, 386, 388, 389, 391, 392, 393, 394, 395, 396, 397, 400, 401, 402, 403, 404, 406, 408, 409, 410, 411, 412, 414, 415, 416, 417, 419, 420, 421, 422, 423, 424, 426, 428, 429, 430, 433, 435, 436, 437, 439, 441, 443, 444, 448, 449, 450, 451, 452, 453, 454, 455, 457, 459, 460, 461, 462, 463, 464, 465, 466, 469, 470, 471, 472, 473, 475, 476, 477, 480, 481, 482, 483, 484, 485, 488, 489, 491, 492, 493, 494, 495, 496, 497, 499] : List ℕ) := by
  decide +kernel

/-- The tail: `12^n` has a zero digit for `n > 26`, given H1 to H4. -/
theorem tail : H1 → H2 → H3 → H4 → ∀ n : ℕ, 26 < n → 0 ∈ Nat.digits 10 (12 ^ n) := by
  intro h1 h2 h3 h4 n hk
  by_cases c1 : n % 500 ∈ ([0, 1, 3, 5, 6, 8, 10, 12, 14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 26, 29, 30, 35, 36, 37, 39, 40, 41, 42, 43, 44, 46, 48, 49, 50, 51, 52, 53, 54, 55, 57, 59, 60, 61, 62, 63, 64, 65, 66, 69, 70, 71, 72, 73, 74, 75, 77, 81, 82, 83, 84, 85, 86, 88, 89, 91, 92, 93, 94, 95, 96, 97, 99, 100, 102, 103, 104, 105, 106, 108, 109, 111, 112, 114, 115, 117, 119, 120, 121, 122, 123, 124] : List ℕ)
  · exact h1 n hk c1
  by_cases c2 : n % 500 ∈ ([125, 126, 128, 129, 130, 133, 135, 136, 137, 139, 140, 141, 142, 144, 146, 148, 149, 150, 151, 152, 154, 155, 159, 160, 161, 162, 163, 164, 165, 166, 169, 170, 171, 172, 173, 174, 175, 176, 177, 180, 181, 182, 183, 184, 185, 186, 191, 192, 193, 194, 195, 196, 197, 199, 200, 201, 202, 203, 204, 205, 206, 208, 209, 210, 211, 212, 216, 217, 221, 222, 223, 224, 225, 226, 228, 229, 230, 233, 236, 239, 240, 241, 242, 243, 246, 248, 249, 251, 252, 253, 254] : List ℕ)
  · exact h2 n hk c2
  by_cases c3 : n % 500 ∈ ([255, 257, 259, 260, 261, 262, 264, 265, 266, 269, 270, 271, 272, 273, 274, 275, 276, 277, 280, 281, 282, 283, 284, 285, 286, 288, 289, 292, 293, 294, 295, 296, 297, 299, 300, 301, 302, 303, 304, 305, 306, 308, 309, 310, 311, 314, 315, 316, 319, 320, 322, 323, 324, 325, 326, 328, 329, 330, 333, 335, 336, 337, 339, 340, 341, 342, 343, 344, 346, 348, 349, 350, 351, 352, 353, 354, 355, 357, 359, 360, 361, 362, 363, 364, 365, 366, 369, 370, 371, 373, 374] : List ℕ)
  · exact h3 n hk c3
  by_cases c4 : n % 500 ∈ ([375, 376, 377, 380, 383, 384, 385, 386, 388, 389, 391, 392, 393, 394, 395, 396, 397, 400, 401, 402, 403, 404, 406, 408, 409, 410, 411, 412, 414, 415, 416, 417, 419, 420, 421, 422, 423, 424, 426, 428, 429, 430, 433, 435, 436, 437, 439, 441, 443, 444, 448, 449, 450, 451, 452, 453, 454, 455, 457, 459, 460, 461, 462, 463, 464, 465, 466, 469, 470, 471, 472, 473, 475, 476, 477, 480, 481, 482, 483, 484, 485, 488, 489, 491, 492, 493, 494, 495, 496, 497, 499] : List ℕ)
  · exact h4 n hk c4
  have hm : n % 500 ∉ (List.range 500).filter (fun c =>
      !((List.range 4).any (fun i => 12 ^ (500 + c) % 10 ^ 4 / 10 ^ i % 10 == 0))) := by
    rw [chk]
    intro hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_append.mp hx with hx | hx
        · exact c1 hx
        · exact c2 hx
      · exact c3 hx
    · exact c4 hx
  have hany : (List.range 4).any (fun i => 12 ^ (500 + n % 500) % 10 ^ 4 / 10 ^ i % 10 == 0) =
      true := by
    by_contra hx
    exact hm (List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ (by norm_num)), by simpa using hx⟩)
  rw [List.any_eq_true] at hany
  obtain ⟨i, hi, hz⟩ := hany
  rw [List.mem_range] at hi
  rw [beq_iff_eq] at hz
  apply digit_mem i (12 ^ n)
  · calc 10 ^ (i + 1) ≤ 10 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ 12 ^ 27 := by norm_num
      _ ≤ 12 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  · rw [digit_mod _ i hi, pow_mod_red n (by omega)]
    exact hz

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a252482.main := by
  intro h1 h2 h3 h4
  refine (Set.finite_Iic 26).subset (fun n hn => ?_)
  rw [Set.mem_Iic]
  by_contra h
  exact hn (tail h1 h2 h3 h4 n (by omega))

end OMA.R_oeis_a252482_R1
