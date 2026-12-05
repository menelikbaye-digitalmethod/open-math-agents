import OMAStatements.S_oeis_a238939

/-!
Reduction oeis-a238939.R1 of A238939 (zero-free powers of 3).

The exponents `k <= 68` are settled by a kernel computation (a digit 0 is exhibited for every `k`
outside the list, and the 23 listed powers are checked zero-free).

For `k ≥ 4` the last 4 decimal digits `3^k mod 10^4` depend only on `k mod 500`: the kernel
checks `3^(4 + 500) ≡ 3^4 (mod 10^4)`, and multiplying by `3^(k - 4)` gives the period for every
`k ≥ 4`. For `k > 68` we have `3^k ≥ 10^4`, so these 4 positions are genuine digits of `3^k`. A
kernel computation shows that for 176 of the 500 classes of `k mod 500` the last 4 digits already
contain a `0`, which settles those classes outright (about 35% of all `k`). The 324
remaining classes are split, in increasing order, into H1 to H4.
-/

namespace OMA.R_oeis_a238939_R1

/-- The first quarter of the 324 classes mod 500 not settled by the last 4 digits. -/
def H1 : Prop := ∀ k : ℕ, 68 < k → k % 500 ∈ ([7, 8, 9, 11, 12, 13, 14, 16, 19, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 39, 43, 44, 45, 46, 47, 48, 52, 53, 56, 57, 58, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 83, 84, 86, 87, 90, 91, 93, 94, 96, 97, 98, 105, 106, 107, 108, 109, 111, 112, 116, 117, 118, 119, 123, 124, 125, 126, 127, 128, 130, 131, 132] : List ℕ) →
  0 ∈ Nat.digits 10 (3 ^ k)

/-- The second quarter of the 324 classes mod 500 not settled by the last 4 digits. -/
def H2 : Prop := ∀ k : ℕ, 68 < k → k % 500 ∈ ([133, 134, 136, 137, 143, 144, 145, 146, 147, 148, 150, 151, 152, 153, 154, 156, 158, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 176, 177, 178, 179, 183, 184, 186, 187, 188, 189, 190, 191, 193, 194, 196, 197, 198, 199, 205, 206, 209, 211, 212, 213, 214, 217, 218, 219, 223, 225, 226, 227, 228, 229, 231, 232, 233, 234, 236, 237, 239, 243, 244, 246, 247, 248, 250, 251, 252, 253, 254, 256, 257] : List ℕ) →
  0 ∈ Nat.digits 10 (3 ^ k)

/-- The third quarter of the 324 classes mod 500 not settled by the last 4 digits. -/
def H3 : Prop := ∀ k : ℕ, 68 < k → k % 500 ∈ ([258, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 276, 277, 278, 279, 283, 284, 286, 287, 288, 289, 290, 291, 293, 294, 298, 299, 305, 306, 307, 308, 309, 311, 312, 313, 314, 316, 317, 318, 319, 324, 325, 326, 327, 329, 330, 331, 332, 333, 336, 337, 339, 343, 344, 345, 346, 347, 348, 350, 351, 352, 353, 354, 356, 357, 358, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 376] : List ℕ) →
  0 ∈ Nat.digits 10 (3 ^ k)

/-- The fourth quarter of the 324 classes mod 500 not settled by the last 4 digits. -/
def H4 : Prop := ∀ k : ℕ, 68 < k → k % 500 ∈ ([377, 378, 379, 383, 384, 386, 387, 388, 389, 390, 391, 393, 394, 396, 397, 399, 405, 406, 407, 408, 409, 411, 412, 413, 414, 416, 417, 418, 419, 423, 424, 425, 428, 429, 430, 431, 432, 433, 434, 436, 437, 439, 443, 445, 446, 447, 448, 450, 451, 454, 456, 457, 458, 463, 464, 465, 466, 467, 468, 469, 470, 471, 473, 474, 476, 477, 478, 479, 483, 484, 486, 487, 488, 489, 490, 493, 494, 496, 497, 498, 499] : List ℕ) →
  0 ∈ Nat.digits 10 (3 ^ k)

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

lemma pow_period : 3 ^ (4 + 500) % 10 ^ 4 = 3 ^ 4 % 10 ^ 4 := by decide +kernel

lemma pow_step (a : ℕ) (ha : 4 ≤ a) : 3 ^ (a + 500) % 10 ^ 4 = 3 ^ a % 10 ^ 4 := by
  obtain ⟨c, rfl⟩ : ∃ c, a = 4 + c := ⟨a - 4, by omega⟩
  rw [show 4 + c + 500 = (4 + 500) + c by ring, pow_add, Nat.mul_mod, pow_period,
    ← Nat.mul_mod, ← pow_add]

lemma pow_iter (a q : ℕ) (ha : 4 ≤ a) : 3 ^ (a + 500 * q) % 10 ^ 4 = 3 ^ a % 10 ^ 4 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show a + 500 * (q + 1) = (a + 500 * q) + 500 by ring, pow_step _ (by omega), ih]

lemma pow_mod_red (k : ℕ) (hk : 4 ≤ k) :
    3 ^ k % 10 ^ 4 = 3 ^ (500 + k % 500) % 10 ^ 4 := by
  rw [← pow_step k hk, show k + 500 = (500 + k % 500) + 500 * (k / 500) by omega,
    pow_iter _ _ (by omega)]

set_option maxRecDepth 100000 in
lemma chk : (List.range 500).filter (fun c =>
    !((List.range 4).any (fun i => 3 ^ (500 + c) % 10 ^ 4 / 10 ^ i % 10 == 0))) =
    ([7, 8, 9, 11, 12, 13, 14, 16, 19, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 39, 43, 44, 45, 46, 47, 48, 52, 53, 56, 57, 58, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 83, 84, 86, 87, 90, 91, 93, 94, 96, 97, 98, 105, 106, 107, 108, 109, 111, 112, 116, 117, 118, 119, 123, 124, 125, 126, 127, 128, 130, 131, 132] : List ℕ) ++ ([133, 134, 136, 137, 143, 144, 145, 146, 147, 148, 150, 151, 152, 153, 154, 156, 158, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 176, 177, 178, 179, 183, 184, 186, 187, 188, 189, 190, 191, 193, 194, 196, 197, 198, 199, 205, 206, 209, 211, 212, 213, 214, 217, 218, 219, 223, 225, 226, 227, 228, 229, 231, 232, 233, 234, 236, 237, 239, 243, 244, 246, 247, 248, 250, 251, 252, 253, 254, 256, 257] : List ℕ) ++
    ([258, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 276, 277, 278, 279, 283, 284, 286, 287, 288, 289, 290, 291, 293, 294, 298, 299, 305, 306, 307, 308, 309, 311, 312, 313, 314, 316, 317, 318, 319, 324, 325, 326, 327, 329, 330, 331, 332, 333, 336, 337, 339, 343, 344, 345, 346, 347, 348, 350, 351, 352, 353, 354, 356, 357, 358, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 376] : List ℕ) ++ ([377, 378, 379, 383, 384, 386, 387, 388, 389, 390, 391, 393, 394, 396, 397, 399, 405, 406, 407, 408, 409, 411, 412, 413, 414, 416, 417, 418, 419, 423, 424, 425, 428, 429, 430, 431, 432, 433, 434, 436, 437, 439, 443, 445, 446, 447, 448, 450, 451, 454, 456, 457, 458, 463, 464, 465, 466, 467, 468, 469, 470, 471, 473, 474, 476, 477, 478, 479, 483, 484, 486, 487, 488, 489, 490, 493, 494, 496, 497, 498, 499] : List ℕ) := by
  decide +kernel

lemma core (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) :
    ∀ k : ℕ, 68 < k → 0 ∈ Nat.digits 10 (3 ^ k) := by
  intro k hk
  by_cases c1 : k % 500 ∈ ([7, 8, 9, 11, 12, 13, 14, 16, 19, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 39, 43, 44, 45, 46, 47, 48, 52, 53, 56, 57, 58, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 83, 84, 86, 87, 90, 91, 93, 94, 96, 97, 98, 105, 106, 107, 108, 109, 111, 112, 116, 117, 118, 119, 123, 124, 125, 126, 127, 128, 130, 131, 132] : List ℕ)
  · exact h1 k hk c1
  by_cases c2 : k % 500 ∈ ([133, 134, 136, 137, 143, 144, 145, 146, 147, 148, 150, 151, 152, 153, 154, 156, 158, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 176, 177, 178, 179, 183, 184, 186, 187, 188, 189, 190, 191, 193, 194, 196, 197, 198, 199, 205, 206, 209, 211, 212, 213, 214, 217, 218, 219, 223, 225, 226, 227, 228, 229, 231, 232, 233, 234, 236, 237, 239, 243, 244, 246, 247, 248, 250, 251, 252, 253, 254, 256, 257] : List ℕ)
  · exact h2 k hk c2
  by_cases c3 : k % 500 ∈ ([258, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 276, 277, 278, 279, 283, 284, 286, 287, 288, 289, 290, 291, 293, 294, 298, 299, 305, 306, 307, 308, 309, 311, 312, 313, 314, 316, 317, 318, 319, 324, 325, 326, 327, 329, 330, 331, 332, 333, 336, 337, 339, 343, 344, 345, 346, 347, 348, 350, 351, 352, 353, 354, 356, 357, 358, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 376] : List ℕ)
  · exact h3 k hk c3
  by_cases c4 : k % 500 ∈ ([377, 378, 379, 383, 384, 386, 387, 388, 389, 390, 391, 393, 394, 396, 397, 399, 405, 406, 407, 408, 409, 411, 412, 413, 414, 416, 417, 418, 419, 423, 424, 425, 428, 429, 430, 431, 432, 433, 434, 436, 437, 439, 443, 445, 446, 447, 448, 450, 451, 454, 456, 457, 458, 463, 464, 465, 466, 467, 468, 469, 470, 471, 473, 474, 476, 477, 478, 479, 483, 484, 486, 487, 488, 489, 490, 493, 494, 496, 497, 498, 499] : List ℕ)
  · exact h4 k hk c4
  have hm : k % 500 ∉ (List.range 500).filter (fun c =>
      !((List.range 4).any (fun i => 3 ^ (500 + c) % 10 ^ 4 / 10 ^ i % 10 == 0))) := by
    rw [chk]
    intro hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_append.mp hx with hx | hx
        · exact c1 hx
        · exact c2 hx
      · exact c3 hx
    · exact c4 hx
  have hany : (List.range 4).any (fun i => 3 ^ (500 + k % 500) % 10 ^ 4 / 10 ^ i % 10 == 0) =
      true := by
    by_contra hx
    exact hm (List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ (by norm_num)), by simpa using hx⟩)
  rw [List.any_eq_true] at hany
  obtain ⟨i, hi, hz⟩ := hany
  rw [List.mem_range] at hi
  rw [beq_iff_eq] at hz
  apply digit_mem i (3 ^ k)
  · calc 10 ^ (i + 1) ≤ 10 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ 3 ^ 69 := by norm_num
      _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  · rw [digit_mod _ i hi, pow_mod_red k (by omega)]
    exact hz

set_option maxRecDepth 100000 in
lemma small_chk : (List.range 69).all (fun k => ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 19, 23, 24, 26, 27, 28, 31, 34, 68] : List ℕ).contains k ||
    (List.range 34).any (fun i => decide (10 ^ (i + 1) ≤ 3 ^ k) && 3 ^ k / 10 ^ i % 10 == 0)) =
    true := by
  decide +kernel

lemma small (k : ℕ) (hk : k ≤ 68) (hz : 0 ∉ Nat.digits 10 (3 ^ k)) :
    k ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 19, 23, 24, 26, 27, 28, 31, 34, 68] : List ℕ) := by
  have h := List.all_eq_true.mp small_chk k (List.mem_range.mpr (by omega))
  rcases Bool.or_eq_true_iff.mp h with h | h
  · simpa using h
  · exfalso
    obtain ⟨i, -, hi⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hi
    exact hz (digit_mem i _ hi.1 hi.2)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a238939.main := by
  intro h1 h2 h3 h4
  ext m
  constructor
  · rintro ⟨⟨k, rfl⟩, hz⟩
    refine ⟨k, ?_, rfl⟩
    have hk : k ≤ 68 := by
      by_contra hk
      exact hz (core h1 h2 h3 h4 k (by omega))
    have := small k hk hz
    simpa using this
  · rintro ⟨k, hk, rfl⟩
    refine ⟨⟨k, rfl⟩, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

end OMA.R_oeis_a238939_R1
