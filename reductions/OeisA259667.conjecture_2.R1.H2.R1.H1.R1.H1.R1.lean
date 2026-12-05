import OMAReductions.R_OeisA259667_conjecture_2_R1_H2_R1_H1_R1

-- Reduction OeisA259667.conjecture_2.R1.H2.R1.H1.R1.H1.R1 of step OeisA259667.conjecture_2.R1.H2.R1.H1.R1.H1
-- Credit: @tugayabdulla
-- Extends the parent's mod-19683 sieve (last 10 ternary digits of 4^j) to mod 59049 (last 11).

/-!
Reduction of `OeisA259667.conjecture_2.R1.H2.R1.H1.R1.H1` (`4^j` has a ternary digit `2`, for `j > 3^45` in 64 classes mod 19683).

The order of `4` mod `3^11` is `59049 = 3^10`, so the last 11 ternary digits of `4^j` depend only
on `j mod 59049`. Each class mod 19683 of the step lifts to three classes mod 59049; a kernel
computation settles the 64 of the 192 lifts whose last 11 ternary digits contain a `2`.
The 128 remaining classes mod 59049 are split, in increasing order, into H1 and H2.
-/

namespace OMA.R_OeisA259667_conjecture_2_R1_H2_R1_H1_R1_H1_R1

/-- Part 1 of 2 of the classes mod 59049 not settled by the last 11 ternary digits. -/
def H1 : Prop := ∀ j : ℕ, 3 ^ 45 < j → j % 59049 ∈ ([1,19684,4,19687,19696,39379,19804,39487,166,19849,280,39646,364,39730,20119,39802,496,39862,20197,39880,523,39889,20278,39961,20413,40096,739,20422,20506,40189,838,20521,20533,40216,922,40288,20656,40339,20686,40369,1093,40459,1165,40531,1225,40591,1228,40594,1243,40609,1468,21151,1624,21307,1657,21340,1732,41098,1741,41107,21466,41149,21556,41239,1900] : List ℕ) → 2 ∈ Nat.digits 3 (4 ^ j)

/-- Part 2 of 2 of the classes mod 59049 not settled by the last 11 ternary digits. -/
def H2 : Prop := ∀ j : ℕ, 3 ^ 45 < j → j % 59049 ∈ ([21583,2038,41404,2053,41419,2116,41482,2188,41554,21874,41557,21952,41635,22036,41719,22150,41833,2551,22234,2623,41989,22366,42049,2782,22465,2917,22600,2944,42310,22846,42529,3190,42556,3280,22963,3352,23035,23095,42778,3415,23098,3433,42799,3568,42934,3658,43024,3673,23356,3685,43051,3844,43210,3919,23602,4060,23743,4225,23908,4414,43780,4456,24139] : List ℕ) → 2 ∈ Nat.digits 3 (4 ^ j)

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
lemma chk : (([1,4,13,121,166,280,364,436,496,514,523,595,730,739,823,838,850,922,973,1003,1093,1165,1225,1228,1243,1468,1624,1657,1732,1741,1783,1873,1900,2038,2053,2116,2188,2191,2269,2353,2467,2551,2623,2683,2782,2917,2944,3163,3190,3280,3352,3412,3415,3433,3568,3658,3673,3685,3844,3919,4060,4225,4414,4456] : List ℕ).flatMap (fun c => (List.range 3).map (fun t => c + 19683 * t))).filter (fun c => (List.range 11).all (fun i => 4 ^ c % 177147 / 3 ^ i % 3 != 2)) =
    [1,19684,4,19687,19696,39379,19804,39487,166,19849,280,39646,364,39730,20119,39802,496,39862,20197,39880,523,39889,20278,39961,20413,40096,739,20422,20506,40189,838,20521,20533,40216,922,40288,20656,40339,20686,40369,1093,40459,1165,40531,1225,40591,1228,40594,1243,40609,1468,21151,1624,21307,1657,21340,1732,41098,1741,41107,21466,41149,21556,41239,1900] ++
    [21583,2038,41404,2053,41419,2116,41482,2188,41554,21874,41557,21952,41635,22036,41719,22150,41833,2551,22234,2623,41989,22366,42049,2782,22465,2917,22600,2944,42310,22846,42529,3190,42556,3280,22963,3352,23035,23095,42778,3415,23098,3433,42799,3568,42934,3658,43024,3673,23356,3685,43051,3844,43210,3919,23602,4060,23743,4225,23908,4414,43780,4456,24139] := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem main : H1 → H2 → OMA.R_OeisA259667_conjecture_2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 j hj hL
  have hL' : j % 19683 ∈ ([1,4,13,121,166,280,364,436,496,514,523,595,730,739,823,838,850,922,973,1003,1093,1165,1225,1228,1243,1468,1624,1657,1732,1741,1783,1873,1900,2038,2053,2116,2188,2191,2269,2353,2467,2551,2623,2683,2782,2917,2944,3163,3190,3280,3352,3412,3415,3433,3568,3658,3673,3685,3844,3919,4060,4225,4414,4456] : List ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hL
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact hL
  by_cases hz : ∃ i, i < 11 ∧ 4 ^ (j % 59049) % 177147 / 3 ^ i % 3 = 2
  · obtain ⟨i, hi, hz⟩ := hz
    apply two_digit i (4 ^ j)
    rw [digit_mod11 _ i hi, pow_mod_red11]
    exact hz
  · have hmem : j % 59049 ∈ (([1,4,13,121,166,280,364,436,496,514,523,595,730,739,823,838,850,922,973,1003,1093,1165,1225,1228,1243,1468,1624,1657,1732,1741,1783,1873,1900,2038,2053,2116,2188,2191,2269,2353,2467,2551,2623,2683,2782,2917,2944,3163,3190,3280,3352,3412,3415,3433,3568,3658,3673,3685,3844,3919,4060,4225,4414,4456] : List ℕ).flatMap (fun c => (List.range 3).map (fun t => c + 19683 * t))).filter (fun c => (List.range 11).all (fun i => 4 ^ c % 177147 / 3 ^ i % 3 != 2)) := by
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

end OMA.R_OeisA259667_conjecture_2_R1_H2_R1_H1_R1_H1_R1
