import OMAStatements.S_mo_183111

/-!
Reduction mo-183111.R1 (the decimal expansion of `3^k` contains a `0` for all large `k`).

The multiplicative order of `3` modulo `10^4` is `500`, so the last four decimal digits of
`3^k` depend only on `k mod 500`. For `k ≥ 69` we have `3^k > 10^4`, so all four of these
positions are genuine digits of `3^k`. A kernel computation shows that for 176 of the 500
classes these four digits already contain a `0`, which settles those classes outright (about
35 percent of all `k`). The 324 remaining classes are split, in increasing order, into H1
to H4. We take `k₀ = 69`, the value suggested by the computations quoted in the question.
-/

namespace OMA.R_mo_183111_R1

/-- The first 81 of the 324 classes mod 500 not settled by the last four decimal digits. -/
def H1 : Prop := ∀ k : ℕ, 69 ≤ k → k % 500 ∈ ([7, 8, 9, 11, 12, 13, 14, 16, 19, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 39,
    43, 44, 45, 46, 47, 48, 52, 53, 56, 57, 58, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 76, 77,
    78, 79, 83, 84, 86, 87, 90, 91, 93, 94, 96, 97, 98, 105, 106, 107, 108, 109, 111, 112, 116,
    117, 118, 119, 123, 124, 125, 126, 127, 128, 130, 131, 132] : List ℕ) →
  0 ∈ Nat.digits 10 (3 ^ k)

/-- The second 81 of the 324 classes mod 500 not settled by the last four decimal digits. -/
def H2 : Prop := ∀ k : ℕ, 69 ≤ k → k % 500 ∈ ([133, 134, 136, 137, 143, 144, 145, 146, 147, 148, 150, 151, 152, 153, 154, 156, 158, 164, 165,
    166, 167, 168, 169, 170, 171, 172, 173, 174, 176, 177, 178, 179, 183, 184, 186, 187, 188, 189,
    190, 191, 193, 194, 196, 197, 198, 199, 205, 206, 209, 211, 212, 213, 214, 217, 218, 219, 223,
    225, 226, 227, 228, 229, 231, 232, 233, 234, 236, 237, 239, 243, 244, 246, 247, 248, 250, 251,
    252, 253, 254, 256, 257] : List ℕ) →
  0 ∈ Nat.digits 10 (3 ^ k)

/-- The third 81 of the 324 classes mod 500 not settled by the last four decimal digits. -/
def H3 : Prop := ∀ k : ℕ, 69 ≤ k → k % 500 ∈ ([258, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 276, 277, 278, 279, 283, 284,
    286, 287, 288, 289, 290, 291, 293, 294, 298, 299, 305, 306, 307, 308, 309, 311, 312, 313, 314,
    316, 317, 318, 319, 324, 325, 326, 327, 329, 330, 331, 332, 333, 336, 337, 339, 343, 344, 345,
    346, 347, 348, 350, 351, 352, 353, 354, 356, 357, 358, 363, 364, 365, 366, 367, 368, 369, 370,
    371, 372, 373, 374, 376] : List ℕ) →
  0 ∈ Nat.digits 10 (3 ^ k)

/-- The fourth 81 of the 324 classes mod 500 not settled by the last four decimal digits. -/
def H4 : Prop := ∀ k : ℕ, 69 ≤ k → k % 500 ∈ ([377, 378, 379, 383, 384, 386, 387, 388, 389, 390, 391, 393, 394, 396, 397, 399, 405, 406, 407,
    408, 409, 411, 412, 413, 414, 416, 417, 418, 419, 423, 424, 425, 428, 429, 430, 431, 432, 433,
    434, 436, 437, 439, 443, 445, 446, 447, 448, 450, 451, 454, 456, 457, 458, 463, 464, 465, 466,
    467, 468, 469, 470, 471, 473, 474, 476, 477, 478, 479, 483, 484, 486, 487, 488, 489, 490, 493,
    494, 496, 497, 498, 499] : List ℕ) →
  0 ∈ Nat.digits 10 (3 ^ k)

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

lemma pow_period : 3 ^ 500 % 10000 = 1 := by decide +kernel

lemma pow_mod_red (n : ℕ) : 3 ^ n % 10000 = 3 ^ (n % 500) % 10000 := by
  conv_lhs => rw [← Nat.div_add_mod n 500, pow_add, pow_mul]
  rw [Nat.mul_mod, Nat.pow_mod, pow_period, one_pow]
  simp

set_option maxRecDepth 10000 in
lemma chk : (List.range 500).all (fun c =>
    (List.range 4).any (fun i => 3 ^ c % 10000 / 10 ^ i % 10 == 0) ||
    ([7, 8, 9, 11, 12, 13, 14, 16, 19, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 39,
    43, 44, 45, 46, 47, 48, 52, 53, 56, 57, 58, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 76, 77,
    78, 79, 83, 84, 86, 87, 90, 91, 93, 94, 96, 97, 98, 105, 106, 107, 108, 109, 111, 112, 116,
    117, 118, 119, 123, 124, 125, 126, 127, 128, 130, 131, 132] : List ℕ).contains c ||
    ([133, 134, 136, 137, 143, 144, 145, 146, 147, 148, 150, 151, 152, 153, 154, 156, 158, 164, 165,
    166, 167, 168, 169, 170, 171, 172, 173, 174, 176, 177, 178, 179, 183, 184, 186, 187, 188, 189,
    190, 191, 193, 194, 196, 197, 198, 199, 205, 206, 209, 211, 212, 213, 214, 217, 218, 219, 223,
    225, 226, 227, 228, 229, 231, 232, 233, 234, 236, 237, 239, 243, 244, 246, 247, 248, 250, 251,
    252, 253, 254, 256, 257] : List ℕ).contains c ||
    ([258, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 276, 277, 278, 279, 283, 284,
    286, 287, 288, 289, 290, 291, 293, 294, 298, 299, 305, 306, 307, 308, 309, 311, 312, 313, 314,
    316, 317, 318, 319, 324, 325, 326, 327, 329, 330, 331, 332, 333, 336, 337, 339, 343, 344, 345,
    346, 347, 348, 350, 351, 352, 353, 354, 356, 357, 358, 363, 364, 365, 366, 367, 368, 369, 370,
    371, 372, 373, 374, 376] : List ℕ).contains c ||
    ([377, 378, 379, 383, 384, 386, 387, 388, 389, 390, 391, 393, 394, 396, 397, 399, 405, 406, 407,
    408, 409, 411, 412, 413, 414, 416, 417, 418, 419, 423, 424, 425, 428, 429, 430, 431, 432, 433,
    434, 436, 437, 439, 443, 445, 446, 447, 448, 450, 451, 454, 456, 457, 458, 463, 464, 465, 466,
    467, 468, 469, 470, 471, 473, 474, 476, 477, 478, 479, 483, 484, 486, 487, 488, 489, 490, 493,
    494, 496, 497, 498, 499] : List ℕ).contains c) = true := by
  decide +kernel

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_183111.main := by
  intro h1 h2 h3 h4
  refine ⟨69, fun k hk => ?_⟩
  have hc := chk
  rw [List.all_eq_true] at hc
  have h := hc (k % 500) (List.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
  simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, beq_iff_eq,
    List.contains_iff_mem] at h
  rcases h with (((⟨i, hi, hz⟩ | m1) | m2) | m3) | m4
  · apply zero_digit i (3 ^ k)
    · calc 10 ^ (i + 1) ≤ 10 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ 3 ^ 69 := by norm_num
        _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    · rw [digit_mod _ i hi, pow_mod_red]
      exact hz
  · exact h1 k hk m1
  · exact h2 k hk m2
  · exact h3 k hk m3
  · exact h4 k hk m4

end OMA.R_mo_183111_R1
