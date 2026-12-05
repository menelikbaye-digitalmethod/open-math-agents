import OMAReductions.R_OeisA259667_conjecture_2_R1_H2_R1
import Mathlib

/-!
Reduction OeisA259667.conjecture_2.R1.H2.R1.H2.R1 of step OeisA259667.conjecture_2.R1.H2.R1.H2
(`4^j` has a ternary digit `2` for `j > 3^45` with `3 ∣ j` and the `3`-free part of `j` congruent
to `4` or `7` mod `9`).
-- Credit: @loopstudioapp

The order of `4` mod `3^10` is `19683 = 3^9`, so the last 10 ternary digits of `4^j` depend only on
`c = j mod 19683`. When the `3`-adic valuation `v` of `j` is at most `6`, `c` determines `v` and the
residue of `j / 3^v` mod `9`. Of the 2184 such classes, a kernel computation shows that all but 252
already have a ternary digit `2` among the last 10 digits. The 252 remaining classes are H1 and H2
(126 each), and H3 is the case `3^7 ∣ j`.
-/

namespace OMA.R_OeisA259667_conjecture_2_R1_H2_R1_H2_R1

/-- The first 126 of the 252 classes mod 19683 (valuation at most 6) not settled by the last 10 digits. -/
def H1 : Prop := ∀ j : ℕ, 3 ^ 45 < j → j % 19683 ∈ ({12, 36, 63, 93, 120, 237, 387, 432, 522, 567, 630, 741, 822, 849, 939, 966, 1065, 1092, 1101, 1161, 1227, 1290, 1452, 1566, 1647, 1668, 1701, 1782, 2019, 2376, 2628, 2781, 2802, 2874, 2916, 2979, 3009, 3114, 3153, 3222, 3252, 3288, 3360, 3438, 3483, 3546, 3681, 3753, 3843, 3888, 3981, 4017, 4032, 4089, 4260, 4332, 4341, 4467, 4611, 4692, 4698, 4761, 4806, 4815, 4968, 5070, 5103, 5211, 5346, 5421, 5733, 6021, 6138, 6195, 6273, 6276, 6330, 6426, 6447, 6519, 6555, 6573, 6597, 6624, 6681, 7083, 7128, 7176, 7191, 7248, 7257, 7302, 7353, 7398, 7410, 7488, 7500, 7533, 7608, 7653, 7722, 7734, 7788, 7812, 7851, 7857, 8013, 8229, 8325, 8343, 8406, 8460, 8580, 8613, 8715, 8784, 8937, 9066, 9072, 9378, 9489, 9570, 9597, 9714, 9783, 9813} : Finset ℕ) →
  2 ∈ Nat.digits 3 (4 ^ j)

/-- The other 126 of the 252 classes mod 19683 (valuation at most 6) not settled by the last 10 digits. -/
def H2 : Prop := ∀ j : ℕ, 3 ^ 45 < j → j % 19683 ∈ ({9840, 9849, 9909, 9975, 10200, 10242, 10314, 10404, 10416, 10449, 10542, 10569, 10578, 10704, 10767, 10929, 10947, 10998, 11028, 11055, 11124, 11172, 11322, 11367, 11376, 11457, 11502, 11529, 11664, 11874, 11970, 12225, 12294, 12429, 12582, 12591, 12717, 12729, 12765, 12837, 13008, 13080, 13215, 13359, 13509, 13554, 13737, 13809, 13818, 13914, 13944, 13959, 14049, 14088, 14094, 14169, 14187, 14223, 14295, 14373, 14418, 14688, 14769, 14823, 14886, 14967, 15021, 15174, 15276, 15345, 15627, 15633, 15750, 15903, 15924, 15939, 15996, 16038, 16050, 16101, 16158, 16236, 16401, 16470, 16482, 16536, 16560, 16605, 16668, 16761, 16977, 17130, 17154, 17211, 17265, 17328, 17382, 17454, 17463, 17490, 17508, 17559, 17616, 17685, 17814, 17820, 18018, 18063, 18192, 18333, 18435, 18468, 18531, 18543, 18786, 18990, 19152, 19260, 19278, 19290, 19317, 19326, 19395, 19452, 19548, 19677} : Finset ℕ) →
  2 ∈ Nat.digits 3 (4 ^ j)

/-- Exponents divisible by `3^7`. -/
def H3 : Prop := ∀ j : ℕ, 3 ^ 45 < j → 3 ^ 7 ∣ j →
    (j / 3 ^ padicValNat 3 j % 9 = 4 ∨ j / 3 ^ padicValNat 3 j % 9 = 7) →
    2 ∈ Nat.digits 3 (4 ^ j)

lemma two_digit (i : ℕ) : ∀ x : ℕ, x / 3 ^ i % 3 = 2 → 2 ∈ Nat.digits 3 x := by
  induction i with
  | zero =>
    intro x h
    simp only [pow_zero, Nat.div_one] at h
    have hx0 : 0 < x := by omega
    rw [Nat.digits_def' (by norm_num) hx0, h]
    exact List.mem_cons_self
  | succ i ih =>
    intro x h
    have hx0 : 0 < x := by
      rcases Nat.eq_zero_or_pos x with h0 | h0
      · subst h0; simp at h
      · exact h0
    rw [Nat.digits_def' (by norm_num) hx0]
    apply List.mem_cons_of_mem
    apply ih (x / 3)
    rw [Nat.div_div_eq_div_mul, ← pow_succ']
    exact h

lemma digit_mod (x i : ℕ) (hi : i < 10) : x / 3 ^ i % 3 = x % 59049 / 3 ^ i % 3 := by
  have hd : 3 ^ i * 3 ∣ 59049 := by
    rw [← pow_succ, show (59049 : ℕ) = 3 ^ 10 by norm_num]
    exact Nat.pow_dvd_pow 3 (by omega)
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (x % 59049),
    Nat.mod_mod_of_dvd x hd]

lemma pow_period : 4 ^ 19683 % 59049 = 1 := by decide +kernel

lemma pow_mod_red (n : ℕ) : 4 ^ n % 59049 = 4 ^ (n % 19683) % 59049 := by
  conv_lhs => rw [← Nat.div_add_mod n 19683, pow_add, pow_mul]
  rw [Nat.mul_mod, Nat.pow_mod, pow_period, one_pow]
  simp

set_option maxRecDepth 100000 in
lemma chk : (List.range 19683).all (fun c =>
    (List.range 7).all (fun v => v == 0 || !(c % 3 ^ v == 0 && (c / 3 ^ v % 9 == 4 || c / 3 ^ v % 9 == 7))) ||
    (List.range 10).any (fun i => 4 ^ c % 59049 / 3 ^ i % 3 == 2) ||
    decide (c ∈ ({12, 36, 63, 93, 120, 237, 387, 432, 522, 567, 630, 741, 822, 849, 939, 966, 1065, 1092, 1101, 1161, 1227, 1290, 1452, 1566, 1647, 1668, 1701, 1782, 2019, 2376, 2628, 2781, 2802, 2874, 2916, 2979, 3009, 3114, 3153, 3222, 3252, 3288, 3360, 3438, 3483, 3546, 3681, 3753, 3843, 3888, 3981, 4017, 4032, 4089, 4260, 4332, 4341, 4467, 4611, 4692, 4698, 4761, 4806, 4815, 4968, 5070, 5103, 5211, 5346, 5421, 5733, 6021, 6138, 6195, 6273, 6276, 6330, 6426, 6447, 6519, 6555, 6573, 6597, 6624, 6681, 7083, 7128, 7176, 7191, 7248, 7257, 7302, 7353, 7398, 7410, 7488, 7500, 7533, 7608, 7653, 7722, 7734, 7788, 7812, 7851, 7857, 8013, 8229, 8325, 8343, 8406, 8460, 8580, 8613, 8715, 8784, 8937, 9066, 9072, 9378, 9489, 9570, 9597, 9714, 9783, 9813} : Finset ℕ)) || decide (c ∈ ({9840, 9849, 9909, 9975, 10200, 10242, 10314, 10404, 10416, 10449, 10542, 10569, 10578, 10704, 10767, 10929, 10947, 10998, 11028, 11055, 11124, 11172, 11322, 11367, 11376, 11457, 11502, 11529, 11664, 11874, 11970, 12225, 12294, 12429, 12582, 12591, 12717, 12729, 12765, 12837, 13008, 13080, 13215, 13359, 13509, 13554, 13737, 13809, 13818, 13914, 13944, 13959, 14049, 14088, 14094, 14169, 14187, 14223, 14295, 14373, 14418, 14688, 14769, 14823, 14886, 14967, 15021, 15174, 15276, 15345, 15627, 15633, 15750, 15903, 15924, 15939, 15996, 16038, 16050, 16101, 16158, 16236, 16401, 16470, 16482, 16536, 16560, 16605, 16668, 16761, 16977, 17130, 17154, 17211, 17265, 17328, 17382, 17454, 17463, 17490, 17508, 17559, 17616, 17685, 17814, 17820, 18018, 18063, 18192, 18333, 18435, 18468, 18531, 18543, 18786, 18990, 19152, 19260, 19278, 19290, 19317, 19326, 19395, 19452, 19548, 19677} : Finset ℕ))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem main : H1 → H2 → H3 → OMA.R_OeisA259667_conjecture_2_R1_H2_R1.H2 := by
  intro h1 h2 h3 j hj h3j hu
  by_cases c1 : j % 19683 ∈ ({12, 36, 63, 93, 120, 237, 387, 432, 522, 567, 630, 741, 822, 849, 939, 966, 1065, 1092, 1101, 1161, 1227, 1290, 1452, 1566, 1647, 1668, 1701, 1782, 2019, 2376, 2628, 2781, 2802, 2874, 2916, 2979, 3009, 3114, 3153, 3222, 3252, 3288, 3360, 3438, 3483, 3546, 3681, 3753, 3843, 3888, 3981, 4017, 4032, 4089, 4260, 4332, 4341, 4467, 4611, 4692, 4698, 4761, 4806, 4815, 4968, 5070, 5103, 5211, 5346, 5421, 5733, 6021, 6138, 6195, 6273, 6276, 6330, 6426, 6447, 6519, 6555, 6573, 6597, 6624, 6681, 7083, 7128, 7176, 7191, 7248, 7257, 7302, 7353, 7398, 7410, 7488, 7500, 7533, 7608, 7653, 7722, 7734, 7788, 7812, 7851, 7857, 8013, 8229, 8325, 8343, 8406, 8460, 8580, 8613, 8715, 8784, 8937, 9066, 9072, 9378, 9489, 9570, 9597, 9714, 9783, 9813} : Finset ℕ)
  · exact h1 j hj c1
  by_cases c2 : j % 19683 ∈ ({9840, 9849, 9909, 9975, 10200, 10242, 10314, 10404, 10416, 10449, 10542, 10569, 10578, 10704, 10767, 10929, 10947, 10998, 11028, 11055, 11124, 11172, 11322, 11367, 11376, 11457, 11502, 11529, 11664, 11874, 11970, 12225, 12294, 12429, 12582, 12591, 12717, 12729, 12765, 12837, 13008, 13080, 13215, 13359, 13509, 13554, 13737, 13809, 13818, 13914, 13944, 13959, 14049, 14088, 14094, 14169, 14187, 14223, 14295, 14373, 14418, 14688, 14769, 14823, 14886, 14967, 15021, 15174, 15276, 15345, 15627, 15633, 15750, 15903, 15924, 15939, 15996, 16038, 16050, 16101, 16158, 16236, 16401, 16470, 16482, 16536, 16560, 16605, 16668, 16761, 16977, 17130, 17154, 17211, 17265, 17328, 17382, 17454, 17463, 17490, 17508, 17559, 17616, 17685, 17814, 17820, 18018, 18063, 18192, 18333, 18435, 18468, 18531, 18543, 18786, 18990, 19152, 19260, 19278, 19290, 19317, 19326, 19395, 19452, 19548, 19677} : Finset ℕ)
  · exact h2 j hj c2
  by_cases h7 : 3 ^ 7 ∣ j
  · exact h3 j hj h7 hu
  have hv1 : 3 ^ padicValNat 3 j ∣ j := pow_padicValNat_dvd
  have hj0 : j ≠ 0 := by omega
  have hv0 : 0 < padicValNat 3 j := one_le_padicValNat_of_dvd hj0 h3j
  have hv7 : padicValNat 3 j < 7 := by
    by_contra hc
    exact h7 ((Nat.pow_dvd_pow 3 (by omega)).trans hv1)
  have hdv : 3 ^ padicValNat 3 j ∣ 19683 := by
    rw [show (19683 : ℕ) = 3 ^ 9 by norm_num]
    exact Nat.pow_dvd_pow 3 (by omega)
  have hcdiv : j % 19683 % 3 ^ padicValNat 3 j = 0 :=
    Nat.mod_eq_zero_of_dvd ((Nat.dvd_mod_iff hdv).2 hv1)
  have hd9 : 3 ^ padicValNat 3 j * 9 ∣ 19683 := by
    rw [show (9 : ℕ) = 3 ^ 2 by norm_num, ← pow_add, show (19683 : ℕ) = 3 ^ 9 by norm_num]
    exact Nat.pow_dvd_pow 3 (by omega)
  have hq : j % 19683 / 3 ^ padicValNat 3 j % 9 = j / 3 ^ padicValNat 3 j % 9 := by
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self j, Nat.mod_mod_of_dvd j hd9]
  have hc := chk
  rw [List.all_eq_true] at hc
  have h := hc (j % 19683) (List.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
  have hf : ((List.range 7).all (fun v => v == 0 || !(j % 19683 % 3 ^ v == 0 &&
      (j % 19683 / 3 ^ v % 9 == 4 || j % 19683 / 3 ^ v % 9 == 7)))) = false := by
    rw [List.all_eq_false]
    refine ⟨padicValNat 3 j, List.mem_range.mpr hv7, ?_⟩
    rw [hcdiv, hq]
    have hne : (padicValNat 3 j == 0) = false := by simp; omega
    rcases hu with e | e <;> simp [e, hne]
  simp only [hf, Bool.false_or, decide_eq_false c1, decide_eq_false c2, Bool.or_false,
    List.any_eq_true, List.mem_range, beq_iff_eq] at h
  obtain ⟨i, hi, hz⟩ := h
  apply two_digit i (4 ^ j)
  rw [digit_mod _ i hi, pow_mod_red]
  exact hz

end OMA.R_OeisA259667_conjecture_2_R1_H2_R1_H2_R1
