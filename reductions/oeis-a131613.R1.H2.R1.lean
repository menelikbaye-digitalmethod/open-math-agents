import OMAReductions.R_oeis_a131613_R1

/-!
Reduction oeis-a131613.R1.H2.R1 of step oeis-a131613.R1.H2 (`3^k` has a decimal digit `9` for every
`k > 10^9`).

The multiplicative order of `3` modulo `10^4` is `500`, so the last four decimal digits of `3^k`
depend only on `k mod 500`. A kernel computation shows that for 193 of the 500 classes these four
digits already contain a `9`, which settles those classes outright (about 39 percent of all
`k`). The 307 remaining classes are split, in increasing order, into H1 to H4.
-/

namespace OMA.R_oeis_a131613_R1_H2_R1

/-- The first 77 of the 307 classes mod 500 not settled by the last four decimal digits. -/
def H1 : Prop := ∀ k : ℕ, 10 ^ 9 < k → k % 500 ∈ ([0, 1, 3, 4, 5, 7, 8, 11, 12, 13, 16, 17, 19, 20, 21, 23, 24, 29, 32, 33, 37, 39, 40, 41, 43,
    44, 45, 47, 48, 49, 51, 52, 53, 55, 56, 57, 59, 60, 63, 65, 67, 68, 69, 71, 72, 75, 77, 79, 80,
    81, 83, 84, 85, 87, 88, 89, 91, 92, 95, 96, 99, 100, 101, 103, 104, 105, 107, 108, 109, 111,
    112, 113, 116, 117, 119, 120, 123] : List ℕ) →
  9 ∈ Nat.digits 10 (3 ^ k)

/-- The second 77 of the 307 classes mod 500 not settled by the last four decimal digits. -/
def H2 : Prop := ∀ k : ℕ, 10 ^ 9 < k → k % 500 ∈ ([124, 125, 129, 132, 133, 135, 136, 137, 139, 140, 141, 143, 144, 145, 147, 148, 149, 151, 152,
    153, 155, 156, 157, 159, 160, 161, 163, 164, 165, 167, 168, 169, 171, 172, 175, 177, 181, 184,
    185, 187, 188, 189, 191, 192, 193, 195, 196, 199, 200, 201, 203, 204, 205, 207, 208, 209, 211,
    212, 213, 216, 217, 220, 221, 223, 224, 225, 229, 232, 233, 235, 236, 239, 240, 241, 243, 244,
    245] : List ℕ) →
  9 ∈ Nat.digits 10 (3 ^ k)

/-- The third 77 of the 307 classes mod 500 not settled by the last four decimal digits. -/
def H3 : Prop := ∀ k : ℕ, 10 ^ 9 < k → k % 500 ∈ ([247, 248, 249, 251, 252, 253, 255, 256, 257, 260, 261, 263, 264, 267, 268, 269, 271, 272, 277,
    279, 280, 281, 283, 287, 288, 289, 291, 292, 293, 295, 296, 299, 300, 301, 303, 304, 305, 307,
    308, 309, 312, 313, 316, 317, 319, 320, 321, 323, 324, 325, 329, 332, 333, 335, 336, 337, 339,
    340, 341, 344, 345, 349, 351, 352, 353, 355, 356, 357, 359, 361, 363, 364, 365, 367, 368, 369,
    372] : List ℕ) →
  9 ∈ Nat.digits 10 (3 ^ k)

/-- The fourth 76 of the 307 classes mod 500 not settled by the last four decimal digits. -/
def H4 : Prop := ∀ k : ℕ, 10 ^ 9 < k → k % 500 ∈ ([375, 379, 380, 381, 383, 384, 385, 387, 388, 389, 391, 393, 395, 396, 399, 400, 401, 403, 404,
    405, 407, 408, 409, 411, 413, 416, 417, 419, 420, 421, 423, 424, 425, 429, 435, 436, 437, 439,
    440, 441, 443, 444, 445, 447, 448, 449, 451, 452, 453, 455, 457, 459, 460, 461, 463, 464, 465,
    467, 471, 472, 475, 477, 479, 480, 481, 483, 484, 485, 488, 489, 491, 492, 493, 495, 496, 499] : List ℕ) →
  9 ∈ Nat.digits 10 (3 ^ k)

lemma digit_eq (i : ℕ) : ∀ x : ℕ, x / 10 ^ i % 10 = 9 → 9 ∈ Nat.digits 10 x := by
  induction i with
  | zero =>
    intro x h
    have hx0 : 0 < x := by
      rcases Nat.eq_zero_or_pos x with hx | hx
      · subst hx; simp at h
      · exact hx
    rw [Nat.digits_def' (by norm_num) hx0]
    simp only [pow_zero, Nat.div_one] at h
    rw [h]; exact List.mem_cons_self
  | succ i ih =>
    intro x h
    have hx0 : 0 < x := by
      rcases Nat.eq_zero_or_pos x with hx | hx
      · subst hx; simp at h
      · exact hx
    rw [Nat.digits_def' (by norm_num) hx0]
    apply List.mem_cons_of_mem
    apply ih (x / 10)
    rw [Nat.div_div_eq_div_mul, ← pow_succ']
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

set_option maxRecDepth 100000 in
lemma chk : (List.range 500).filter (fun c =>
    (List.range 4).all (fun i => 3 ^ c % 10000 / 10 ^ i % 10 != 9)) =
    [0, 1, 3, 4, 5, 7, 8, 11, 12, 13, 16, 17, 19, 20, 21, 23, 24, 29, 32, 33, 37, 39, 40, 41, 43,
    44, 45, 47, 48, 49, 51, 52, 53, 55, 56, 57, 59, 60, 63, 65, 67, 68, 69, 71, 72, 75, 77, 79, 80,
    81, 83, 84, 85, 87, 88, 89, 91, 92, 95, 96, 99, 100, 101, 103, 104, 105, 107, 108, 109, 111,
    112, 113, 116, 117, 119, 120, 123] ++
    [124, 125, 129, 132, 133, 135, 136, 137, 139, 140, 141, 143, 144, 145, 147, 148, 149, 151, 152,
    153, 155, 156, 157, 159, 160, 161, 163, 164, 165, 167, 168, 169, 171, 172, 175, 177, 181, 184,
    185, 187, 188, 189, 191, 192, 193, 195, 196, 199, 200, 201, 203, 204, 205, 207, 208, 209, 211,
    212, 213, 216, 217, 220, 221, 223, 224, 225, 229, 232, 233, 235, 236, 239, 240, 241, 243, 244,
    245] ++
    [247, 248, 249, 251, 252, 253, 255, 256, 257, 260, 261, 263, 264, 267, 268, 269, 271, 272, 277,
    279, 280, 281, 283, 287, 288, 289, 291, 292, 293, 295, 296, 299, 300, 301, 303, 304, 305, 307,
    308, 309, 312, 313, 316, 317, 319, 320, 321, 323, 324, 325, 329, 332, 333, 335, 336, 337, 339,
    340, 341, 344, 345, 349, 351, 352, 353, 355, 356, 357, 359, 361, 363, 364, 365, 367, 368, 369,
    372] ++
    [375, 379, 380, 381, 383, 384, 385, 387, 388, 389, 391, 393, 395, 396, 399, 400, 401, 403, 404,
    405, 407, 408, 409, 411, 413, 416, 417, 419, 420, 421, 423, 424, 425, 429, 435, 436, 437, 439,
    440, 441, 443, 444, 445, 447, 448, 449, 451, 452, 453, 455, 457, 459, 460, 461, 463, 464, 465,
    467, 471, 472, 475, 477, 479, 480, 481, 483, 484, 485, 488, 489, 491, 492, 493, 495, 496, 499] := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a131613_R1.H2 := by
  intro h1 h2 h3 h4 k hk
  by_cases hz : ∃ i, i < 4 ∧ 3 ^ (k % 500) % 10000 / 10 ^ i % 10 = 9
  · obtain ⟨i, hi, hz⟩ := hz
    apply digit_eq i (3 ^ k)
    rw [digit_mod _ i hi, pow_mod_red]
    exact hz
  · have hmem : k % 500 ∈ (List.range 500).filter (fun c =>
    (List.range 4).all (fun i => 3 ^ c % 10000 / 10 ^ i % 10 != 9)) := by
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

end OMA.R_oeis_a131613_R1_H2_R1
