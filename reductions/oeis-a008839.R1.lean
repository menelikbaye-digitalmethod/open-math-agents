import OMAStatements.S_oeis_a008839

/-!
Reduction oeis-a008839.R1 of A008839 (`5^k` has a decimal digit `0` for every `k > 58`).

For `k ≥ 12` the last twelve decimal digits `5^k mod 10^12` depend only on `k mod 1024`: modulo
`5^12` the power is `0`, and modulo `2^12` the multiplicative order of `5` is `2^10 = 1024`
(the kernel checks `5^(12 + 1024) ≡ 5^12 mod 10^12`). For `k > 58` we have `5^k > 10^12`, so
these twelve positions are genuine digits of `5^k`. A kernel computation shows that for
714 of the 1024 classes of `k mod 1024` the last twelve digits already contain a `0`, which
settles those classes outright (about 70% of all `k`). The 310 remaining classes are split, in
increasing order, into H1 to H4.
-/

namespace OMA.R_oeis_a008839_R1

/-- The first quarter of the 310 classes mod 1024 not settled by the last twelve digits. -/
def H1 : Prop := ∀ k : ℕ, 58 < k → k % 1024 ∈ ({2, 3, 17, 18, 25, 26, 27, 30, 33, 41, 42, 43, 46, 47, 50, 51, 57, 58, 62, 63, 65, 66, 67, 75, 82, 89, 90, 91, 95, 97, 98, 99, 105, 106, 107, 110, 111, 113, 115, 121, 122, 123, 126, 127, 131, 145, 146, 147, 153, 154, 155, 159, 163, 170, 171, 175, 177, 185, 186, 187, 191, 193, 194, 195, 203, 209, 210, 211, 217, 218, 219, 222, 223, 225, 226, 227, 233} : Finset ℕ) →
  0 ∈ Nat.digits 10 (5 ^ k)

/-- The second quarter of the 310 classes mod 1024 not settled by the last twelve digits. -/
def H2 : Prop := ∀ k : ℕ, 58 < k → k % 1024 ∈ ({234, 235, 238, 239, 241, 242, 243, 251, 254, 255, 259, 273, 274, 275, 281, 282, 283, 286, 287, 289, 297, 298, 299, 302, 303, 305, 306, 307, 313, 314, 318, 319, 322, 323, 331, 345, 347, 353, 354, 361, 362, 363, 366, 369, 379, 399, 401, 402, 403, 409, 410, 411, 419, 427, 430, 431, 433, 434, 435, 441, 442, 443, 446, 447, 459, 465, 466, 467, 474, 478, 479, 481, 482, 483, 490, 494, 495, 497} : Finset ℕ) →
  0 ∈ Nat.digits 10 (5 ^ k)

/-- The third quarter of the 310 classes mod 1024 not settled by the last twelve digits. -/
def H3 : Prop := ∀ k : ℕ, 58 < k → k % 1024 ∈ ({498, 499, 510, 511, 514, 515, 529, 530, 531, 537, 538, 542, 543, 545, 553, 554, 555, 558, 559, 563, 570, 574, 575, 577, 578, 579, 587, 594, 601, 603, 606, 607, 609, 610, 618, 622, 623, 625, 627, 633, 634, 635, 638, 639, 643, 657, 658, 659, 666, 667, 671, 675, 682, 683, 686, 687, 689, 691, 697, 698, 705, 706, 707, 715, 721, 722, 723, 729, 730, 731, 734, 735, 737, 738, 739, 745, 746} : Finset ℕ) →
  0 ∈ Nat.digits 10 (5 ^ k)

/-- The fourth quarter of the 310 classes mod 1024 not settled by the last twelve digits. -/
def H4 : Prop := ∀ k : ℕ, 58 < k → k % 1024 ∈ ({747, 751, 753, 754, 755, 763, 766, 767, 787, 793, 794, 795, 798, 799, 801, 809, 810, 811, 814, 815, 817, 818, 819, 825, 831, 833, 834, 835, 843, 857, 863, 865, 866, 873, 874, 875, 878, 879, 890, 891, 894, 911, 913, 914, 915, 921, 922, 923, 929, 931, 942, 943, 945, 946, 947, 953, 954, 955, 958, 959, 962, 963, 971, 978, 979, 985, 986, 990, 991, 993, 994, 995, 1006, 1007, 1009, 1011, 1022, 1023} : Finset ℕ) →
  0 ∈ Nat.digits 10 (5 ^ k)

lemma zero_digit (i : ℕ) : ∀ x : ℕ, 10 ^ (i + 1) ≤ x → x / 10 ^ i % 10 = 0 → 0 ∈ Nat.digits 10 x := by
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

lemma digit_mod (x i : ℕ) (hi : i < 12) : x / 10 ^ i % 10 = x % 10 ^ 12 / 10 ^ i % 10 := by
  have hd : 10 ^ i * 10 ∣ 10 ^ 12 := by
    rw [← pow_succ]
    exact Nat.pow_dvd_pow 10 (by omega)
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (x % 10 ^ 12),
    Nat.mod_mod_of_dvd x hd]

lemma pow_period : 5 ^ (12 + 1024) % 10 ^ 12 = 5 ^ 12 % 10 ^ 12 := by decide +kernel

lemma pow_step (a : ℕ) (ha : 12 ≤ a) : 5 ^ (a + 1024) % 10 ^ 12 = 5 ^ a % 10 ^ 12 := by
  obtain ⟨b, rfl⟩ : ∃ b, a = 12 + b := ⟨a - 12, by omega⟩
  rw [show 12 + b + 1024 = (12 + 1024) + b by ring, pow_add, Nat.mul_mod, pow_period,
    ← Nat.mul_mod, ← pow_add]

lemma pow_iter (a q : ℕ) (ha : 12 ≤ a) : 5 ^ (a + 1024 * q) % 10 ^ 12 = 5 ^ a % 10 ^ 12 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show a + 1024 * (q + 1) = (a + 1024 * q) + 1024 by ring, pow_step _ (by omega), ih]

lemma pow_mod_red (k : ℕ) (hk : 12 ≤ k) : 5 ^ k % 10 ^ 12 = 5 ^ (1024 + k % 1024) % 10 ^ 12 := by
  rw [← pow_step k hk, show k + 1024 = (1024 + k % 1024) + 1024 * (k / 1024) by omega,
    pow_iter _ _ (by omega)]

set_option maxRecDepth 20000 in
lemma chk : (List.range 1024).all (fun c =>
    (List.range 12).any (fun i => 5 ^ (1024 + c) % 10 ^ 12 / 10 ^ i % 10 == 0) ||
    decide (c ∈ ({2, 3, 17, 18, 25, 26, 27, 30, 33, 41, 42, 43, 46, 47, 50, 51, 57, 58, 62, 63, 65, 66, 67, 75, 82, 89, 90, 91, 95, 97, 98, 99, 105, 106, 107, 110, 111, 113, 115, 121, 122, 123, 126, 127, 131, 145, 146, 147, 153, 154, 155, 159, 163, 170, 171, 175, 177, 185, 186, 187, 191, 193, 194, 195, 203, 209, 210, 211, 217, 218, 219, 222, 223, 225, 226, 227, 233} : Finset ℕ)) ||
    decide (c ∈ ({234, 235, 238, 239, 241, 242, 243, 251, 254, 255, 259, 273, 274, 275, 281, 282, 283, 286, 287, 289, 297, 298, 299, 302, 303, 305, 306, 307, 313, 314, 318, 319, 322, 323, 331, 345, 347, 353, 354, 361, 362, 363, 366, 369, 379, 399, 401, 402, 403, 409, 410, 411, 419, 427, 430, 431, 433, 434, 435, 441, 442, 443, 446, 447, 459, 465, 466, 467, 474, 478, 479, 481, 482, 483, 490, 494, 495, 497} : Finset ℕ)) ||
    decide (c ∈ ({498, 499, 510, 511, 514, 515, 529, 530, 531, 537, 538, 542, 543, 545, 553, 554, 555, 558, 559, 563, 570, 574, 575, 577, 578, 579, 587, 594, 601, 603, 606, 607, 609, 610, 618, 622, 623, 625, 627, 633, 634, 635, 638, 639, 643, 657, 658, 659, 666, 667, 671, 675, 682, 683, 686, 687, 689, 691, 697, 698, 705, 706, 707, 715, 721, 722, 723, 729, 730, 731, 734, 735, 737, 738, 739, 745, 746} : Finset ℕ)) ||
    decide (c ∈ ({747, 751, 753, 754, 755, 763, 766, 767, 787, 793, 794, 795, 798, 799, 801, 809, 810, 811, 814, 815, 817, 818, 819, 825, 831, 833, 834, 835, 843, 857, 863, 865, 866, 873, 874, 875, 878, 879, 890, 891, 894, 911, 913, 914, 915, 921, 922, 923, 929, 931, 942, 943, 945, 946, 947, 953, 954, 955, 958, 959, 962, 963, 971, 978, 979, 985, 986, 990, 991, 993, 994, 995, 1006, 1007, 1009, 1011, 1022, 1023} : Finset ℕ))) = true := by
  decide +kernel

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a008839.main := by
  intro h1 h2 h3 h4 k hk
  by_cases c1 : k % 1024 ∈ ({2, 3, 17, 18, 25, 26, 27, 30, 33, 41, 42, 43, 46, 47, 50, 51, 57, 58, 62, 63, 65, 66, 67, 75, 82, 89, 90, 91, 95, 97, 98, 99, 105, 106, 107, 110, 111, 113, 115, 121, 122, 123, 126, 127, 131, 145, 146, 147, 153, 154, 155, 159, 163, 170, 171, 175, 177, 185, 186, 187, 191, 193, 194, 195, 203, 209, 210, 211, 217, 218, 219, 222, 223, 225, 226, 227, 233} : Finset ℕ)
  · exact h1 k hk c1
  by_cases c2 : k % 1024 ∈ ({234, 235, 238, 239, 241, 242, 243, 251, 254, 255, 259, 273, 274, 275, 281, 282, 283, 286, 287, 289, 297, 298, 299, 302, 303, 305, 306, 307, 313, 314, 318, 319, 322, 323, 331, 345, 347, 353, 354, 361, 362, 363, 366, 369, 379, 399, 401, 402, 403, 409, 410, 411, 419, 427, 430, 431, 433, 434, 435, 441, 442, 443, 446, 447, 459, 465, 466, 467, 474, 478, 479, 481, 482, 483, 490, 494, 495, 497} : Finset ℕ)
  · exact h2 k hk c2
  by_cases c3 : k % 1024 ∈ ({498, 499, 510, 511, 514, 515, 529, 530, 531, 537, 538, 542, 543, 545, 553, 554, 555, 558, 559, 563, 570, 574, 575, 577, 578, 579, 587, 594, 601, 603, 606, 607, 609, 610, 618, 622, 623, 625, 627, 633, 634, 635, 638, 639, 643, 657, 658, 659, 666, 667, 671, 675, 682, 683, 686, 687, 689, 691, 697, 698, 705, 706, 707, 715, 721, 722, 723, 729, 730, 731, 734, 735, 737, 738, 739, 745, 746} : Finset ℕ)
  · exact h3 k hk c3
  by_cases c4 : k % 1024 ∈ ({747, 751, 753, 754, 755, 763, 766, 767, 787, 793, 794, 795, 798, 799, 801, 809, 810, 811, 814, 815, 817, 818, 819, 825, 831, 833, 834, 835, 843, 857, 863, 865, 866, 873, 874, 875, 878, 879, 890, 891, 894, 911, 913, 914, 915, 921, 922, 923, 929, 931, 942, 943, 945, 946, 947, 953, 954, 955, 958, 959, 962, 963, 971, 978, 979, 985, 986, 990, 991, 993, 994, 995, 1006, 1007, 1009, 1011, 1022, 1023} : Finset ℕ)
  · exact h4 k hk c4
  have hc := chk
  rw [List.all_eq_true] at hc
  have h := hc (k % 1024) (List.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
  simp only [decide_eq_false c1, decide_eq_false c2, decide_eq_false c3, decide_eq_false c4,
    Bool.or_false, List.any_eq_true, List.mem_range, beq_iff_eq] at h
  obtain ⟨i, hi, hz⟩ := h
  apply zero_digit i (5 ^ k)
  · calc 10 ^ (i + 1) ≤ 10 ^ 12 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ 5 ^ 59 := by norm_num
      _ ≤ 5 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  · rw [digit_mod _ i hi, pow_mod_red k (by omega)]
    exact hz

end OMA.R_oeis_a008839_R1
