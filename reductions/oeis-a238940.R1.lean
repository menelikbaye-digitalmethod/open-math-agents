import OMAStatements.S_oeis_a238940

/-!
Reduction oeis-a238940.R1 of A238940 (zero-free powers of 4).

For `k ≥ 4` the last 4 decimal digits `4^k mod 10^4` depend only on `k mod 500`: the kernel
checks `4^(4 + 500) ≡ 4^4 (mod 10^4)`, and multiplying by `4^(k - 4)` gives the period for every
`k ≥ 4`. For `k > 43` we have `4^k ≥ 10^4`, so these 4 positions are genuine digits of `4^k`. A
kernel computation shows that for 140 of the 500 classes of `k mod 500` the last 4 digits already
contain a `0`, which settles those classes outright (about 28% of all `k`). The 360
remaining classes are split, in increasing order, into H1 to H4. The exponents `k <= 43` are
settled by a kernel computation that exhibits a digit 0 for every `k` outside the list, and the
16 listed powers are checked zero-free with norm_num.
-/

namespace OMA.R_oeis_a238940_R1

/-- The first quarter of the 360 classes mod 500 not settled by the last 4 digits. -/
def H1 : Prop := ∀ k : ℕ, 43 < k → k % 500 ∈ ([0, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 25, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 45, 46, 47, 49, 50, 54, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 70, 73, 74, 75, 76, 77, 78, 79, 80, 82, 84, 85, 86, 87, 88, 90, 92, 93, 95, 96, 97, 98, 99, 100, 104, 107, 108, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 126, 127, 128] : List ℕ) →
  0 ∈ Nat.digits 10 (4 ^ k)

/-- The second quarter of the 360 classes mod 500 not settled by the last 4 digits. -/
def H2 : Prop := ∀ k : ℕ, 43 < k → k % 500 ∈ ([129, 130, 132, 133, 134, 135, 136, 137, 138, 139, 140, 143, 145, 146, 147, 148, 149, 150, 154, 157, 158, 159, 160, 162, 164, 165, 166, 167, 168, 169, 170, 172, 173, 174, 175, 176, 177, 178, 179, 180, 182, 183, 184, 185, 186, 187, 188, 189, 190, 192, 193, 195, 196, 197, 198, 199, 200, 204, 207, 208, 209, 210, 212, 213, 214, 215, 216, 217, 219, 220, 222, 223, 224, 225, 226, 227, 228, 229, 232, 233, 234, 235, 236, 238, 239, 242, 243, 247, 248, 249] : List ℕ) →
  0 ∈ Nat.digits 10 (4 ^ k)

/-- The third quarter of the 360 classes mod 500 not settled by the last 4 digits. -/
def H3 : Prop := ∀ k : ℕ, 43 < k → k % 500 ∈ ([250, 257, 258, 259, 260, 262, 263, 264, 265, 266, 267, 268, 269, 270, 272, 273, 275, 277, 278, 279, 280, 282, 283, 284, 285, 286, 287, 288, 289, 290, 292, 293, 295, 296, 297, 299, 300, 304, 308, 309, 310, 312, 313, 314, 315, 316, 317, 318, 320, 323, 324, 325, 326, 327, 328, 329, 330, 332, 334, 335, 336, 337, 338, 340, 342, 343, 345, 346, 347, 348, 349, 350, 354, 357, 358, 362, 363, 364, 365, 366, 367, 368, 369, 370, 372, 373, 374, 376, 377, 378] : List ℕ) →
  0 ∈ Nat.digits 10 (4 ^ k)

/-- The fourth quarter of the 360 classes mod 500 not settled by the last 4 digits. -/
def H4 : Prop := ∀ k : ℕ, 43 < k → k % 500 ∈ ([379, 380, 382, 383, 384, 385, 386, 387, 388, 389, 390, 393, 395, 396, 397, 398, 399, 400, 404, 407, 408, 409, 410, 412, 414, 415, 416, 417, 418, 419, 420, 422, 423, 424, 425, 426, 427, 428, 429, 430, 432, 433, 434, 435, 436, 437, 438, 439, 440, 442, 443, 445, 446, 447, 448, 449, 450, 454, 457, 458, 459, 460, 462, 463, 464, 465, 466, 467, 469, 470, 472, 473, 474, 475, 476, 477, 478, 479, 482, 483, 484, 485, 486, 488, 489, 492, 493, 497, 498, 499] : List ℕ) →
  0 ∈ Nat.digits 10 (4 ^ k)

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

lemma pow_period : 4 ^ (4 + 500) % 10 ^ 4 = 4 ^ 4 % 10 ^ 4 := by decide +kernel

lemma pow_step (a : ℕ) (ha : 4 ≤ a) : 4 ^ (a + 500) % 10 ^ 4 = 4 ^ a % 10 ^ 4 := by
  obtain ⟨c, rfl⟩ : ∃ c, a = 4 + c := ⟨a - 4, by omega⟩
  rw [show 4 + c + 500 = (4 + 500) + c by ring, pow_add, Nat.mul_mod, pow_period,
    ← Nat.mul_mod, ← pow_add]

lemma pow_iter (a q : ℕ) (ha : 4 ≤ a) : 4 ^ (a + 500 * q) % 10 ^ 4 = 4 ^ a % 10 ^ 4 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show a + 500 * (q + 1) = (a + 500 * q) + 500 by ring, pow_step _ (by omega), ih]

lemma pow_mod_red (k : ℕ) (hk : 4 ≤ k) :
    4 ^ k % 10 ^ 4 = 4 ^ (500 + k % 500) % 10 ^ 4 := by
  rw [← pow_step k hk, show k + 500 = (500 + k % 500) + 500 * (k / 500) by omega,
    pow_iter _ _ (by omega)]

set_option maxRecDepth 100000 in
lemma chk : (List.range 500).filter (fun c =>
    !((List.range 4).any (fun i => 4 ^ (500 + c) % 10 ^ 4 / 10 ^ i % 10 == 0))) =
    ([0, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 25, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 45, 46, 47, 49, 50, 54, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 70, 73, 74, 75, 76, 77, 78, 79, 80, 82, 84, 85, 86, 87, 88, 90, 92, 93, 95, 96, 97, 98, 99, 100, 104, 107, 108, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 126, 127, 128] : List ℕ) ++ ([129, 130, 132, 133, 134, 135, 136, 137, 138, 139, 140, 143, 145, 146, 147, 148, 149, 150, 154, 157, 158, 159, 160, 162, 164, 165, 166, 167, 168, 169, 170, 172, 173, 174, 175, 176, 177, 178, 179, 180, 182, 183, 184, 185, 186, 187, 188, 189, 190, 192, 193, 195, 196, 197, 198, 199, 200, 204, 207, 208, 209, 210, 212, 213, 214, 215, 216, 217, 219, 220, 222, 223, 224, 225, 226, 227, 228, 229, 232, 233, 234, 235, 236, 238, 239, 242, 243, 247, 248, 249] : List ℕ) ++
    ([250, 257, 258, 259, 260, 262, 263, 264, 265, 266, 267, 268, 269, 270, 272, 273, 275, 277, 278, 279, 280, 282, 283, 284, 285, 286, 287, 288, 289, 290, 292, 293, 295, 296, 297, 299, 300, 304, 308, 309, 310, 312, 313, 314, 315, 316, 317, 318, 320, 323, 324, 325, 326, 327, 328, 329, 330, 332, 334, 335, 336, 337, 338, 340, 342, 343, 345, 346, 347, 348, 349, 350, 354, 357, 358, 362, 363, 364, 365, 366, 367, 368, 369, 370, 372, 373, 374, 376, 377, 378] : List ℕ) ++ ([379, 380, 382, 383, 384, 385, 386, 387, 388, 389, 390, 393, 395, 396, 397, 398, 399, 400, 404, 407, 408, 409, 410, 412, 414, 415, 416, 417, 418, 419, 420, 422, 423, 424, 425, 426, 427, 428, 429, 430, 432, 433, 434, 435, 436, 437, 438, 439, 440, 442, 443, 445, 446, 447, 448, 449, 450, 454, 457, 458, 459, 460, 462, 463, 464, 465, 466, 467, 469, 470, 472, 473, 474, 475, 476, 477, 478, 479, 482, 483, 484, 485, 486, 488, 489, 492, 493, 497, 498, 499] : List ℕ) := by
  decide +kernel

lemma core (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) :
    ∀ k : ℕ, 43 < k → 0 ∈ Nat.digits 10 (4 ^ k) := by
  intro k hk
  by_cases c1 : k % 500 ∈ ([0, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 25, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 45, 46, 47, 49, 50, 54, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 70, 73, 74, 75, 76, 77, 78, 79, 80, 82, 84, 85, 86, 87, 88, 90, 92, 93, 95, 96, 97, 98, 99, 100, 104, 107, 108, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 126, 127, 128] : List ℕ)
  · exact h1 k hk c1
  by_cases c2 : k % 500 ∈ ([129, 130, 132, 133, 134, 135, 136, 137, 138, 139, 140, 143, 145, 146, 147, 148, 149, 150, 154, 157, 158, 159, 160, 162, 164, 165, 166, 167, 168, 169, 170, 172, 173, 174, 175, 176, 177, 178, 179, 180, 182, 183, 184, 185, 186, 187, 188, 189, 190, 192, 193, 195, 196, 197, 198, 199, 200, 204, 207, 208, 209, 210, 212, 213, 214, 215, 216, 217, 219, 220, 222, 223, 224, 225, 226, 227, 228, 229, 232, 233, 234, 235, 236, 238, 239, 242, 243, 247, 248, 249] : List ℕ)
  · exact h2 k hk c2
  by_cases c3 : k % 500 ∈ ([250, 257, 258, 259, 260, 262, 263, 264, 265, 266, 267, 268, 269, 270, 272, 273, 275, 277, 278, 279, 280, 282, 283, 284, 285, 286, 287, 288, 289, 290, 292, 293, 295, 296, 297, 299, 300, 304, 308, 309, 310, 312, 313, 314, 315, 316, 317, 318, 320, 323, 324, 325, 326, 327, 328, 329, 330, 332, 334, 335, 336, 337, 338, 340, 342, 343, 345, 346, 347, 348, 349, 350, 354, 357, 358, 362, 363, 364, 365, 366, 367, 368, 369, 370, 372, 373, 374, 376, 377, 378] : List ℕ)
  · exact h3 k hk c3
  by_cases c4 : k % 500 ∈ ([379, 380, 382, 383, 384, 385, 386, 387, 388, 389, 390, 393, 395, 396, 397, 398, 399, 400, 404, 407, 408, 409, 410, 412, 414, 415, 416, 417, 418, 419, 420, 422, 423, 424, 425, 426, 427, 428, 429, 430, 432, 433, 434, 435, 436, 437, 438, 439, 440, 442, 443, 445, 446, 447, 448, 449, 450, 454, 457, 458, 459, 460, 462, 463, 464, 465, 466, 467, 469, 470, 472, 473, 474, 475, 476, 477, 478, 479, 482, 483, 484, 485, 486, 488, 489, 492, 493, 497, 498, 499] : List ℕ)
  · exact h4 k hk c4
  have hm : k % 500 ∉ (List.range 500).filter (fun c =>
      !((List.range 4).any (fun i => 4 ^ (500 + c) % 10 ^ 4 / 10 ^ i % 10 == 0))) := by
    rw [chk]
    intro hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_append.mp hx with hx | hx
        · exact c1 hx
        · exact c2 hx
      · exact c3 hx
    · exact c4 hx
  have hany : (List.range 4).any (fun i => 4 ^ (500 + k % 500) % 10 ^ 4 / 10 ^ i % 10 == 0) =
      true := by
    by_contra hx
    exact hm (List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ (by norm_num)), by simpa using hx⟩)
  rw [List.any_eq_true] at hany
  obtain ⟨i, hi, hz⟩ := hany
  rw [List.mem_range] at hi
  rw [beq_iff_eq] at hz
  apply digit_mem i (4 ^ k)
  · calc 10 ^ (i + 1) ≤ 10 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ 4 ^ 44 := by norm_num
      _ ≤ 4 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  · rw [digit_mod _ i hi, pow_mod_red k (by omega)]
    exact hz

set_option maxRecDepth 100000 in
lemma small_chk : (List.range 44).all (fun k => ([0, 1, 2, 3, 4, 7, 8, 9, 12, 14, 16, 17, 18, 36, 38, 43] : List ℕ).contains k ||
    (List.range 27).any (fun i => decide (10 ^ (i + 1) ≤ 4 ^ k) && 4 ^ k / 10 ^ i % 10 == 0)) =
    true := by
  decide +kernel

lemma small (k : ℕ) (hk : k ≤ 43) (hz : 0 ∉ Nat.digits 10 (4 ^ k)) :
    k ∈ ([0, 1, 2, 3, 4, 7, 8, 9, 12, 14, 16, 17, 18, 36, 38, 43] : List ℕ) := by
  have h := List.all_eq_true.mp small_chk k (List.mem_range.mpr (by omega))
  rcases Bool.or_eq_true_iff.mp h with h | h
  · simpa using h
  · exfalso
    obtain ⟨i, -, hi⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hi
    exact hz (digit_mem i _ hi.1 hi.2)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a238940.main := by
  intro h1 h2 h3 h4
  ext m
  constructor
  · rintro ⟨⟨k, rfl⟩, hz⟩
    refine ⟨k, ?_, rfl⟩
    have hk : k ≤ 43 := by
      by_contra hk
      exact hz (core h1 h2 h3 h4 k (by omega))
    have := small k hk hz
    simpa using this
  · rintro ⟨k, hk, rfl⟩
    refine ⟨⟨k, rfl⟩, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

end OMA.R_oeis_a238940_R1
