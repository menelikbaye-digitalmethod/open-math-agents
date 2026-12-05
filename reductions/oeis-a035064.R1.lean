import OMAStatements.S_oeis_a035064

namespace OMA.R_oeis_a035064_R1
open OMA.S_oeis_a035064

/- The digit-position and periodicity arguments adapt the suffix lemmas in the
   merged reduction of OEIS A238936. The residue table here is for powers of two. -/
lemma digit_mem (i : ℕ) : ∀ x : ℕ, 10 ^ (i + 1) ≤ x → x / 10 ^ i % 10 = 9 → 9 ∈ Nat.digits 10 x := by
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


/- Of the 500 possible suffixes indexed by the exponent, 364 avoid the target digit. -/
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
private theorem classify : ∀ r : Fin 500,
    r.val ∈ ([2, 4, 6, 8, 10, 14, 16, 18, 20, 22, 24, 26, 28, 30, 36, 40, 42, 44, 46, 48, 50, 58, 64, 66, 68, 70, 74, 78, 80, 82, 84, 86, 88, 90, 94, 96, 98, 100, 102, 104, 106, 108, 110, 114, 116, 118, 120, 122, 124, 126, 128, 130, 134, 136, 140, 142, 144, 146, 148, 150, 158, 164, 166, 168, 170, 174, 176, 178, 180, 182, 184, 188, 190, 194, 196, 198, 200, 202, 204, 206, 208, 214, 216, 218, 220, 222, 226, 228, 234, 236, 244, 246, 248, 250, 264, 266, 268, 270, 274, 276, 278, 280, 282, 284, 286, 288, 290, 294, 296, 300, 304, 306, 308, 310, 314, 316, 318, 320, 322, 324, 326, 328, 330, 334, 336, 340, 342, 344, 348, 350, 358, 366, 368, 370, 374, 376, 378, 380, 382, 384, 386, 390, 396, 398, 400, 402, 404, 406, 408, 410, 414, 418, 420, 422, 424, 426, 430, 434, 436, 440, 442, 444, 446, 448, 450, 458, 464, 466, 474, 476, 478, 480, 482, 484, 486, 488, 490, 494, 496, 498] : List ℕ) ∨ r.val ∈ ([1, 3, 5, 7, 9, 11, 15, 17, 19, 21, 23, 25, 27, 31, 35, 37, 39, 41, 43, 45, 47, 49, 51, 57, 59, 63, 65, 69, 71, 77, 79, 81, 85, 87, 89, 91, 95, 97, 99, 101, 103, 105, 107, 109, 111, 115, 117, 119, 123, 125, 127, 131, 135, 137, 139, 141, 143, 145, 147, 149, 151, 157, 159, 163, 165, 169, 171, 175, 177, 179, 181, 183, 187, 189, 191, 195, 197, 199, 201, 203, 205, 207, 209, 211, 215, 217, 219, 221, 223, 225, 227, 235, 237, 243, 245, 247, 249, 251, 263, 265, 269, 271, 275, 277, 281, 283, 285, 287, 289, 291, 295, 297, 299, 301, 305, 307, 309, 311, 315, 317, 319, 321, 323, 325, 327, 331, 335, 339, 341, 343, 345, 349, 357, 359, 369, 371, 375, 377, 379, 381, 383, 385, 387, 389, 391, 397, 399, 401, 403, 405, 407, 409, 411, 415, 419, 421, 423, 425, 431, 435, 437, 439, 441, 443, 445, 447, 451, 457, 459, 463, 465, 471, 475, 477, 479, 481, 483, 485, 487, 489, 491, 495, 497, 499] : List ℕ) ∨
    ∃ i : Fin 4, 2^(500+r.val) % 10000 / 10^i.val % 10 = 9 := by decide +kernel

/-- The surviving even exponent classes. -/
def H1 : Prop := {k : ℕ | k % 500 ∈ ([2, 4, 6, 8, 10, 14, 16, 18, 20, 22, 24, 26, 28, 30, 36, 40, 42, 44, 46, 48, 50, 58, 64, 66, 68, 70, 74, 78, 80, 82, 84, 86, 88, 90, 94, 96, 98, 100, 102, 104, 106, 108, 110, 114, 116, 118, 120, 122, 124, 126, 128, 130, 134, 136, 140, 142, 144, 146, 148, 150, 158, 164, 166, 168, 170, 174, 176, 178, 180, 182, 184, 188, 190, 194, 196, 198, 200, 202, 204, 206, 208, 214, 216, 218, 220, 222, 226, 228, 234, 236, 244, 246, 248, 250, 264, 266, 268, 270, 274, 276, 278, 280, 282, 284, 286, 288, 290, 294, 296, 300, 304, 306, 308, 310, 314, 316, 318, 320, 322, 324, 326, 328, 330, 334, 336, 340, 342, 344, 348, 350, 358, 366, 368, 370, 374, 376, 378, 380, 382, 384, 386, 390, 396, 398, 400, 402, 404, 406, 408, 410, 414, 418, 420, 422, 424, 426, 430, 434, 436, 440, 442, 444, 446, 448, 450, 458, 464, 466, 474, 476, 478, 480, 482, 484, 486, 488, 490, 494, 496, 498] : List ℕ) ∧ noDigitNine k}.Finite

/-- The surviving odd exponent classes. -/
def H2 : Prop := {k : ℕ | k % 500 ∈ ([1, 3, 5, 7, 9, 11, 15, 17, 19, 21, 23, 25, 27, 31, 35, 37, 39, 41, 43, 45, 47, 49, 51, 57, 59, 63, 65, 69, 71, 77, 79, 81, 85, 87, 89, 91, 95, 97, 99, 101, 103, 105, 107, 109, 111, 115, 117, 119, 123, 125, 127, 131, 135, 137, 139, 141, 143, 145, 147, 149, 151, 157, 159, 163, 165, 169, 171, 175, 177, 179, 181, 183, 187, 189, 191, 195, 197, 199, 201, 203, 205, 207, 209, 211, 215, 217, 219, 221, 223, 225, 227, 235, 237, 243, 245, 247, 249, 251, 263, 265, 269, 271, 275, 277, 281, 283, 285, 287, 289, 291, 295, 297, 299, 301, 305, 307, 309, 311, 315, 317, 319, 321, 323, 325, 327, 331, 335, 339, 341, 343, 345, 349, 357, 359, 369, 371, 375, 377, 379, 381, 383, 385, 387, 389, 391, 397, 399, 401, 403, 405, 407, 409, 411, 415, 419, 421, 423, 425, 431, 435, 437, 439, 441, 443, 445, 447, 451, 457, 459, 463, 465, 471, 475, 477, 479, 481, 483, 485, 487, 489, 491, 495, 497, 499] : List ℕ) ∧ noDigitNine k}.Finite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a035064.main := by
  intro h1 h2
  apply (((Set.finite_Iic (15 : ℕ)).union h1).union h2).subset
  intro k hk
  by_cases small : k ≤ 15
  · exact Or.inl (Or.inl small)
  have bound : 10000 ≤ 2^k := by
    calc
      10000 ≤ 2^(16:ℕ) := by decide
      _ ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
  rcases classify ⟨k%500,Nat.mod_lt _ (by decide)⟩ with even | odd | ⟨i,hit⟩
  · exact Or.inl (Or.inr ⟨even,hk⟩)
  · exact Or.inr ⟨odd,hk⟩
  · have powBound : 10^(i.val+1) ≤ 10^4 :=
      Nat.pow_le_pow_right (by decide) (by have := i.isLt; omega)
    have digit : 9 ∈ Nat.digits 10 (2^k) := by
      apply digit_mem i _ (powBound.trans bound)
      rw [digit_mod _ _ i.isLt, pow_mod_red _ (by omega)]
      exact hit
    exact (hk 9 digit rfl).elim

end OMA.R_oeis_a035064_R1
