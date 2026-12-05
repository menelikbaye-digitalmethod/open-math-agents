import OMAStatements.S_oeis_a240945

/-!
Reduction oeis-a240945.R1 of A240945 (zero-free powers of 9 are finite).

For `k ≥ 4` the last 4 decimal digits `9^k mod 10^4` depend only on `k mod 500`: the kernel
checks `9^(4 + 500) ≡ 9^4 (mod 10^4)`, and multiplying by `9^(k - 4)` gives the period for every
`k ≥ 4`. For `k > 34` we have `9^k ≥ 10^4`, so these 4 positions are genuine digits of `9^k`. A
kernel computation shows that for 176 of the 500 classes of `k mod 500` the last 4 digits already
contain a `0`, which settles those classes outright (about 35% of all `k`). The 324
remaining classes are split, in increasing order, into H1 to H4. Together they give that
every `9^k` with `k > 34` has a digit 0, so the zero-free powers of 9 lie among `9^0, ..., 9^34`.
-/

namespace OMA.R_oeis_a240945_R1

/-- The first quarter of the 324 classes mod 500 not settled by the last 4 digits. -/
def H1 : Prop := ∀ k : ℕ, 34 < k → k % 500 ∈ ([4, 6, 7, 8, 12, 13, 14, 15, 16, 17, 18, 22, 23, 24, 26, 28, 29, 32, 33, 34, 35, 36, 37, 38, 39, 42, 43, 45, 47, 48, 49, 53, 54, 56, 58, 59, 62, 63, 64, 65, 66, 67, 68, 72, 73, 74, 75, 76, 77, 78, 79, 82, 83, 84, 85, 86, 87, 88, 89, 92, 93, 94, 95, 97, 98, 99, 103, 106, 107, 109, 113, 114, 116, 117, 118, 122, 123, 124, 125, 126, 127] : List ℕ) →
  0 ∈ Nat.digits 10 (9 ^ k)

/-- The second quarter of the 324 classes mod 500 not settled by the last 4 digits. -/
def H2 : Prop := ∀ k : ℕ, 34 < k → k % 500 ∈ ([128, 129, 132, 133, 134, 135, 136, 137, 138, 139, 142, 143, 144, 145, 147, 149, 153, 154, 156, 157, 158, 159, 162, 163, 165, 166, 168, 172, 173, 174, 175, 176, 177, 178, 179, 182, 183, 184, 185, 186, 187, 188, 189, 192, 193, 194, 195, 197, 198, 203, 204, 206, 207, 208, 209, 212, 214, 215, 216, 217, 218, 223, 224, 225, 227, 228, 229, 232, 233, 234, 235, 237, 238, 239, 242, 243, 244, 245, 247, 248, 249] : List ℕ) →
  0 ∈ Nat.digits 10 (9 ^ k)

/-- The third quarter of the 324 classes mod 500 not settled by the last 4 digits. -/
def H3 : Prop := ∀ k : ℕ, 34 < k → k % 500 ∈ ([254, 256, 257, 258, 262, 263, 264, 265, 266, 267, 268, 272, 273, 274, 276, 278, 279, 282, 283, 284, 285, 286, 287, 288, 289, 292, 293, 295, 297, 298, 299, 303, 304, 306, 308, 309, 312, 313, 314, 315, 316, 317, 318, 322, 323, 324, 325, 326, 327, 328, 329, 332, 333, 334, 335, 336, 337, 338, 339, 342, 343, 344, 345, 347, 348, 349, 353, 356, 357, 359, 363, 364, 366, 367, 368, 372, 373, 374, 375, 376, 377] : List ℕ) →
  0 ∈ Nat.digits 10 (9 ^ k)

/-- The fourth quarter of the 324 classes mod 500 not settled by the last 4 digits. -/
def H4 : Prop := ∀ k : ℕ, 34 < k → k % 500 ∈ ([378, 379, 382, 383, 384, 385, 386, 387, 388, 389, 392, 393, 394, 395, 397, 399, 403, 404, 406, 407, 408, 409, 412, 413, 415, 416, 418, 422, 423, 424, 425, 426, 427, 428, 429, 432, 433, 434, 435, 436, 437, 438, 439, 442, 443, 444, 445, 447, 448, 453, 454, 456, 457, 458, 459, 462, 464, 465, 466, 467, 468, 473, 474, 475, 477, 478, 479, 482, 483, 484, 485, 487, 488, 489, 492, 493, 494, 495, 497, 498, 499] : List ℕ) →
  0 ∈ Nat.digits 10 (9 ^ k)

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

lemma pow_period : 9 ^ (4 + 500) % 10 ^ 4 = 9 ^ 4 % 10 ^ 4 := by decide +kernel

lemma pow_step (a : ℕ) (ha : 4 ≤ a) : 9 ^ (a + 500) % 10 ^ 4 = 9 ^ a % 10 ^ 4 := by
  obtain ⟨c, rfl⟩ : ∃ c, a = 4 + c := ⟨a - 4, by omega⟩
  rw [show 4 + c + 500 = (4 + 500) + c by ring, pow_add, Nat.mul_mod, pow_period,
    ← Nat.mul_mod, ← pow_add]

lemma pow_iter (a q : ℕ) (ha : 4 ≤ a) : 9 ^ (a + 500 * q) % 10 ^ 4 = 9 ^ a % 10 ^ 4 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show a + 500 * (q + 1) = (a + 500 * q) + 500 by ring, pow_step _ (by omega), ih]

lemma pow_mod_red (k : ℕ) (hk : 4 ≤ k) :
    9 ^ k % 10 ^ 4 = 9 ^ (500 + k % 500) % 10 ^ 4 := by
  rw [← pow_step k hk, show k + 500 = (500 + k % 500) + 500 * (k / 500) by omega,
    pow_iter _ _ (by omega)]

set_option maxRecDepth 100000 in
lemma chk : (List.range 500).filter (fun c =>
    !((List.range 4).any (fun i => 9 ^ (500 + c) % 10 ^ 4 / 10 ^ i % 10 == 0))) =
    ([4, 6, 7, 8, 12, 13, 14, 15, 16, 17, 18, 22, 23, 24, 26, 28, 29, 32, 33, 34, 35, 36, 37, 38, 39, 42, 43, 45, 47, 48, 49, 53, 54, 56, 58, 59, 62, 63, 64, 65, 66, 67, 68, 72, 73, 74, 75, 76, 77, 78, 79, 82, 83, 84, 85, 86, 87, 88, 89, 92, 93, 94, 95, 97, 98, 99, 103, 106, 107, 109, 113, 114, 116, 117, 118, 122, 123, 124, 125, 126, 127] : List ℕ) ++ ([128, 129, 132, 133, 134, 135, 136, 137, 138, 139, 142, 143, 144, 145, 147, 149, 153, 154, 156, 157, 158, 159, 162, 163, 165, 166, 168, 172, 173, 174, 175, 176, 177, 178, 179, 182, 183, 184, 185, 186, 187, 188, 189, 192, 193, 194, 195, 197, 198, 203, 204, 206, 207, 208, 209, 212, 214, 215, 216, 217, 218, 223, 224, 225, 227, 228, 229, 232, 233, 234, 235, 237, 238, 239, 242, 243, 244, 245, 247, 248, 249] : List ℕ) ++
    ([254, 256, 257, 258, 262, 263, 264, 265, 266, 267, 268, 272, 273, 274, 276, 278, 279, 282, 283, 284, 285, 286, 287, 288, 289, 292, 293, 295, 297, 298, 299, 303, 304, 306, 308, 309, 312, 313, 314, 315, 316, 317, 318, 322, 323, 324, 325, 326, 327, 328, 329, 332, 333, 334, 335, 336, 337, 338, 339, 342, 343, 344, 345, 347, 348, 349, 353, 356, 357, 359, 363, 364, 366, 367, 368, 372, 373, 374, 375, 376, 377] : List ℕ) ++ ([378, 379, 382, 383, 384, 385, 386, 387, 388, 389, 392, 393, 394, 395, 397, 399, 403, 404, 406, 407, 408, 409, 412, 413, 415, 416, 418, 422, 423, 424, 425, 426, 427, 428, 429, 432, 433, 434, 435, 436, 437, 438, 439, 442, 443, 444, 445, 447, 448, 453, 454, 456, 457, 458, 459, 462, 464, 465, 466, 467, 468, 473, 474, 475, 477, 478, 479, 482, 483, 484, 485, 487, 488, 489, 492, 493, 494, 495, 497, 498, 499] : List ℕ) := by
  decide +kernel

lemma core (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) :
    ∀ k : ℕ, 34 < k → 0 ∈ Nat.digits 10 (9 ^ k) := by
  intro k hk
  by_cases c1 : k % 500 ∈ ([4, 6, 7, 8, 12, 13, 14, 15, 16, 17, 18, 22, 23, 24, 26, 28, 29, 32, 33, 34, 35, 36, 37, 38, 39, 42, 43, 45, 47, 48, 49, 53, 54, 56, 58, 59, 62, 63, 64, 65, 66, 67, 68, 72, 73, 74, 75, 76, 77, 78, 79, 82, 83, 84, 85, 86, 87, 88, 89, 92, 93, 94, 95, 97, 98, 99, 103, 106, 107, 109, 113, 114, 116, 117, 118, 122, 123, 124, 125, 126, 127] : List ℕ)
  · exact h1 k hk c1
  by_cases c2 : k % 500 ∈ ([128, 129, 132, 133, 134, 135, 136, 137, 138, 139, 142, 143, 144, 145, 147, 149, 153, 154, 156, 157, 158, 159, 162, 163, 165, 166, 168, 172, 173, 174, 175, 176, 177, 178, 179, 182, 183, 184, 185, 186, 187, 188, 189, 192, 193, 194, 195, 197, 198, 203, 204, 206, 207, 208, 209, 212, 214, 215, 216, 217, 218, 223, 224, 225, 227, 228, 229, 232, 233, 234, 235, 237, 238, 239, 242, 243, 244, 245, 247, 248, 249] : List ℕ)
  · exact h2 k hk c2
  by_cases c3 : k % 500 ∈ ([254, 256, 257, 258, 262, 263, 264, 265, 266, 267, 268, 272, 273, 274, 276, 278, 279, 282, 283, 284, 285, 286, 287, 288, 289, 292, 293, 295, 297, 298, 299, 303, 304, 306, 308, 309, 312, 313, 314, 315, 316, 317, 318, 322, 323, 324, 325, 326, 327, 328, 329, 332, 333, 334, 335, 336, 337, 338, 339, 342, 343, 344, 345, 347, 348, 349, 353, 356, 357, 359, 363, 364, 366, 367, 368, 372, 373, 374, 375, 376, 377] : List ℕ)
  · exact h3 k hk c3
  by_cases c4 : k % 500 ∈ ([378, 379, 382, 383, 384, 385, 386, 387, 388, 389, 392, 393, 394, 395, 397, 399, 403, 404, 406, 407, 408, 409, 412, 413, 415, 416, 418, 422, 423, 424, 425, 426, 427, 428, 429, 432, 433, 434, 435, 436, 437, 438, 439, 442, 443, 444, 445, 447, 448, 453, 454, 456, 457, 458, 459, 462, 464, 465, 466, 467, 468, 473, 474, 475, 477, 478, 479, 482, 483, 484, 485, 487, 488, 489, 492, 493, 494, 495, 497, 498, 499] : List ℕ)
  · exact h4 k hk c4
  have hm : k % 500 ∉ (List.range 500).filter (fun c =>
      !((List.range 4).any (fun i => 9 ^ (500 + c) % 10 ^ 4 / 10 ^ i % 10 == 0))) := by
    rw [chk]
    intro hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_append.mp hx with hx | hx
        · exact c1 hx
        · exact c2 hx
      · exact c3 hx
    · exact c4 hx
  have hany : (List.range 4).any (fun i => 9 ^ (500 + k % 500) % 10 ^ 4 / 10 ^ i % 10 == 0) =
      true := by
    by_contra hx
    exact hm (List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ (by norm_num)), by simpa using hx⟩)
  rw [List.any_eq_true] at hany
  obtain ⟨i, hi, hz⟩ := hany
  rw [List.mem_range] at hi
  rw [beq_iff_eq] at hz
  apply digit_mem i (9 ^ k)
  · calc 10 ^ (i + 1) ≤ 10 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ 9 ^ 35 := by norm_num
      _ ≤ 9 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  · rw [digit_mod _ i hi, pow_mod_red k (by omega)]
    exact hz

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a240945.main := by
  intro h1 h2 h3 h4
  apply Set.Finite.subset ((Set.finite_Iic 34).image (fun k : ℕ => 9 ^ k))
  rintro m ⟨⟨k, rfl⟩, hz⟩
  refine ⟨k, ?_, rfl⟩
  by_contra hk
  exact hz (core h1 h2 h3 h4 k (by simp at hk; omega))

end OMA.R_oeis_a240945_R1
