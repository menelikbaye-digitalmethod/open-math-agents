import OMAReductions.R_OeisA259667_conjecture_2_R1_H2_R1_H1_R1

-- Reduction OeisA259667.conjecture_2.R1.H2.R1.H1.R1.H3.R1 of step OeisA259667.conjecture_2.R1.H2.R1.H1.R1.H3
-- Credit: @tugayabdulla
-- Extends the parent's mod-19683 sieve (last 10 ternary digits of 4^j) to mod 59049 (last 11).

/-!
Reduction of `OeisA259667.conjecture_2.R1.H2.R1.H1.R1.H3` (`4^j` has a ternary digit `2`, for `j > 3^45` in 64 classes mod 19683).

The order of `4` mod `3^11` is `59049 = 3^10`, so the last 11 ternary digits of `4^j` depend only
on `j mod 59049`. Each class mod 19683 of the step lifts to three classes mod 59049; a kernel
computation settles the 64 of the 192 lifts whose last 11 ternary digits contain a `2`.
The 128 remaining classes mod 59049 are split, in increasing order, into H1 and H2.
-/

namespace OMA.R_OeisA259667_conjecture_2_R1_H2_R1_H1_R1_H3_R1

/-- Part 1 of 2 of the classes mod 59049 not settled by the last 11 ternary digits. -/
def H1 : Prop := ∀ j : ℕ, 3 ^ 45 < j → j % 59049 ∈ ([9031,48397,28756,48439,28927,48610,9328,48694,9481,48847,9505,48871,9676,49042,9757,29440,9841,29524,9892,29575,9913,29596,9976,29659,9994,49360,10129,49495,10219,49585,10288,49654,10405,49771,10480,30163,10621,30304,10705,30388,10723,30406,10786,30469,10858,30541,10948,50314,10975,50341,11017,30700,11029,50395,11044,30727,11056,50422,11128,50494,30862,50545,11182,30865,11458] : List ℕ) → 2 ∈ Nat.digits 3 (4 ^ j)

/-- Part 2 of 2 of the classes mod 59049 not settled by the last 11 ternary digits. -/
def H2 : Prop := ∀ j : ℕ, 3 ^ 45 < j → j % 59049 ∈ ([50824,11515,31198,31375,51058,11758,51124,11857,31540,31789,51472,12178,51544,12181,31864,12187,51553,12316,31999,12322,32005,12403,32086,12406,32089,32242,51925,32401,52084,32593,52276,32728,52411,13135,32818,13162,32845,13216,32899,13231,52597,13243,32926,13315,32998,13366,33049,33085,52768,33088,52771,13447,52813,33169,52852,13558,33241,33328,53011,13717,33400,13852,33535] : List ℕ) → 2 ∈ Nat.digits 3 (4 ^ j)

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

lemma digit_mod11 (x i : ℕ) (hi : i < 11) : x / 3 ^ i % 3 = x % 177147 / 3 ^ i % 3 := by
  have hd : 3 ^ i * 3 ∣ 177147 := by
    rw [← pow_succ, show (177147 : ℕ) = 3 ^ 11 by norm_num]
    exact Nat.pow_dvd_pow 3 (by omega)
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (x % 177147),
    Nat.mod_mod_of_dvd x hd]

lemma pow_period11 : 4 ^ 59049 % 177147 = 1 := by decide +kernel

lemma pow_mod_red11 (n : ℕ) : 4 ^ n % 177147 = 4 ^ (n % 59049) % 177147 := by
  conv_lhs => rw [← Nat.div_add_mod n 59049, pow_add, pow_mul]
  rw [Nat.mul_mod, Nat.pow_mod, pow_period11, one_pow]
  simp

set_option maxRecDepth 100000 in
lemma chk : (([9031,9073,9244,9328,9481,9505,9676,9757,9841,9892,9913,9976,9994,10129,10219,10288,10405,10480,10621,10705,10723,10786,10858,10948,10975,11017,11029,11044,11056,11128,11179,11182,11458,11515,11692,11758,11857,12106,12178,12181,12187,12316,12322,12403,12406,12559,12718,12910,13045,13135,13162,13216,13231,13243,13315,13366,13402,13405,13447,13486,13558,13645,13717,13852] : List ℕ).flatMap (fun c => (List.range 3).map (fun t => c + 19683 * t))).filter (fun c => (List.range 11).all (fun i => 4 ^ c % 177147 / 3 ^ i % 3 != 2)) =
    [9031,48397,28756,48439,28927,48610,9328,48694,9481,48847,9505,48871,9676,49042,9757,29440,9841,29524,9892,29575,9913,29596,9976,29659,9994,49360,10129,49495,10219,49585,10288,49654,10405,49771,10480,30163,10621,30304,10705,30388,10723,30406,10786,30469,10858,30541,10948,50314,10975,50341,11017,30700,11029,50395,11044,30727,11056,50422,11128,50494,30862,50545,11182,30865,11458] ++
    [50824,11515,31198,31375,51058,11758,51124,11857,31540,31789,51472,12178,51544,12181,31864,12187,51553,12316,31999,12322,32005,12403,32086,12406,32089,32242,51925,32401,52084,32593,52276,32728,52411,13135,32818,13162,32845,13216,32899,13231,52597,13243,32926,13315,32998,13366,33049,33085,52768,33088,52771,13447,52813,33169,52852,13558,33241,33328,53011,13717,33400,13852,33535] := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem main : H1 → H2 → OMA.R_OeisA259667_conjecture_2_R1_H2_R1_H1_R1.H3 := by
  intro h1 h2 j hj hL
  have hL' : j % 19683 ∈ ([9031,9073,9244,9328,9481,9505,9676,9757,9841,9892,9913,9976,9994,10129,10219,10288,10405,10480,10621,10705,10723,10786,10858,10948,10975,11017,11029,11044,11056,11128,11179,11182,11458,11515,11692,11758,11857,12106,12178,12181,12187,12316,12322,12403,12406,12559,12718,12910,13045,13135,13162,13216,13231,13243,13315,13366,13402,13405,13447,13486,13558,13645,13717,13852] : List ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hL
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact hL
  by_cases hz : ∃ i, i < 11 ∧ 4 ^ (j % 59049) % 177147 / 3 ^ i % 3 = 2
  · obtain ⟨i, hi, hz⟩ := hz
    apply two_digit i (4 ^ j)
    rw [digit_mod11 _ i hi, pow_mod_red11]
    exact hz
  · have hmem : j % 59049 ∈ (([9031,9073,9244,9328,9481,9505,9676,9757,9841,9892,9913,9976,9994,10129,10219,10288,10405,10480,10621,10705,10723,10786,10858,10948,10975,11017,11029,11044,11056,11128,11179,11182,11458,11515,11692,11758,11857,12106,12178,12181,12187,12316,12322,12403,12406,12559,12718,12910,13045,13135,13162,13216,13231,13243,13315,13366,13402,13405,13447,13486,13558,13645,13717,13852] : List ℕ).flatMap (fun c => (List.range 3).map (fun t => c + 19683 * t))).filter (fun c => (List.range 11).all (fun i => 4 ^ c % 177147 / 3 ^ i % 3 != 2)) := by
      rw [List.mem_filter]
      refine ⟨List.mem_flatMap.2 ⟨j % 19683, hL', List.mem_map.2 ⟨j % 59049 / 19683, List.mem_range.2 (by omega), by omega⟩⟩, ?_⟩
      rw [List.all_eq_true]
      intro i hi
      rw [List.mem_range] at hi
      exact bne_iff_ne.mpr (fun h => hz ⟨i, hi, h⟩)
    rw [chk] at hmem
    simp only [List.mem_append] at hmem
    rcases hmem with m1 | m2
    · exact h1 j hj m1
    · exact h2 j hj m2

end OMA.R_OeisA259667_conjecture_2_R1_H2_R1_H1_R1_H3_R1
