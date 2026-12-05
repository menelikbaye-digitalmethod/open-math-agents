import OMAReductions.R_OeisA259667_conjecture_2_R1_H2_R1_H1_R1

-- Reduction OeisA259667.conjecture_2.R1.H2.R1.H1.R1.H2.R1 of step OeisA259667.conjecture_2.R1.H2.R1.H1.R1.H2
-- Credit: @tugayabdulla
-- Extends the parent's mod-19683 sieve (last 10 ternary digits of 4^j) to mod 59049 (last 11).

/-!
Reduction of `OeisA259667.conjecture_2.R1.H2.R1.H1.R1.H2` (`4^j` has a ternary digit `2`, for `j > 3^45` in 64 classes mod 19683).

The order of `4` mod `3^11` is `59049 = 3^10`, so the last 11 ternary digits of `4^j` depend only
on `j mod 59049`. Each class mod 19683 of the step lifts to three classes mod 59049; a kernel
computation settles the 64 of the 192 lifts whose last 11 ternary digits contain a `2`.
The 128 remaining classes mod 59049 are split, in increasing order, into H1 and H2.
-/

namespace OMA.R_OeisA259667_conjecture_2_R1_H2_R1_H1_R1_H2_R1

/-- Part 1 of 2 of the classes mod 59049 not settled by the last 11 ternary digits. -/
def H1 : Prop := ∀ j : ℕ, 3 ^ 45 < j → j % 59049 ∈ ([4468,43834,4483,24166,4567,43933,24301,43984,4888,44254,24796,44479,24814,44497,24895,44578,5224,24907,5347,44713,5350,44716,25228,44911,5620,25303,5626,44992,5755,25438,5761,25444,5845,25528,5860,45226,5872,25555,25798,45481,25957,45640,6427,26110,6490,26173,6562,26245,6565,26248,6601,26284,6655,26338,6670,46036,6727,26410,6754,26437,6805,26488,26527,46210] : List ℕ) → 2 ∈ Nat.digits 3 (4 ^ j)

/-- Part 2 of 2 of the classes mod 59049 not settled by the last 11 ternary digits. -/
def H2 : Prop := ∀ j : ℕ, 3 ^ 45 < j → j % 59049 ∈ ([6886,46252,7057,46423,26758,46441,26977,46660,7300,26983,7399,27082,27094,46777,7489,27172,27217,46900,27253,46936,7654,47020,27388,47071,7726,47092,7732,27415,7789,47155,27496,47179,7948,47314,8101,27784,8218,27901,8293,47659,8302,47668,28117,47800,8461,28144,8518,47884,8599,47965,8614,47980,8677,48043,8749,48115,28435,48118,28513,48196,28597,48280,8995,48361] : List ℕ) → 2 ∈ Nat.digits 3 (4 ^ j)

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
lemma chk : (([4468,4483,4567,4618,4888,5113,5131,5212,5224,5347,5350,5545,5620,5626,5755,5761,5845,5860,5872,6115,6274,6427,6490,6562,6565,6601,6655,6670,6727,6754,6805,6844,6886,7057,7075,7294,7300,7399,7411,7489,7534,7570,7654,7705,7726,7732,7789,7813,7948,8101,8218,8293,8302,8434,8461,8518,8599,8614,8677,8749,8752,8830,8914,8995] : List ℕ).flatMap (fun c => (List.range 3).map (fun t => c + 19683 * t))).filter (fun c => (List.range 11).all (fun i => 4 ^ c % 177147 / 3 ^ i % 3 != 2)) =
    [4468,43834,4483,24166,4567,43933,24301,43984,4888,44254,24796,44479,24814,44497,24895,44578,5224,24907,5347,44713,5350,44716,25228,44911,5620,25303,5626,44992,5755,25438,5761,25444,5845,25528,5860,45226,5872,25555,25798,45481,25957,45640,6427,26110,6490,26173,6562,26245,6565,26248,6601,26284,6655,26338,6670,46036,6727,26410,6754,26437,6805,26488,26527,46210] ++
    [6886,46252,7057,46423,26758,46441,26977,46660,7300,26983,7399,27082,27094,46777,7489,27172,27217,46900,27253,46936,7654,47020,27388,47071,7726,47092,7732,27415,7789,47155,27496,47179,7948,47314,8101,27784,8218,27901,8293,47659,8302,47668,28117,47800,8461,28144,8518,47884,8599,47965,8614,47980,8677,48043,8749,48115,28435,48118,28513,48196,28597,48280,8995,48361] := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem main : H1 → H2 → OMA.R_OeisA259667_conjecture_2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 j hj hL
  have hL' : j % 19683 ∈ ([4468,4483,4567,4618,4888,5113,5131,5212,5224,5347,5350,5545,5620,5626,5755,5761,5845,5860,5872,6115,6274,6427,6490,6562,6565,6601,6655,6670,6727,6754,6805,6844,6886,7057,7075,7294,7300,7399,7411,7489,7534,7570,7654,7705,7726,7732,7789,7813,7948,8101,8218,8293,8302,8434,8461,8518,8599,8614,8677,8749,8752,8830,8914,8995] : List ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hL
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact hL
  by_cases hz : ∃ i, i < 11 ∧ 4 ^ (j % 59049) % 177147 / 3 ^ i % 3 = 2
  · obtain ⟨i, hi, hz⟩ := hz
    apply two_digit i (4 ^ j)
    rw [digit_mod11 _ i hi, pow_mod_red11]
    exact hz
  · have hmem : j % 59049 ∈ (([4468,4483,4567,4618,4888,5113,5131,5212,5224,5347,5350,5545,5620,5626,5755,5761,5845,5860,5872,6115,6274,6427,6490,6562,6565,6601,6655,6670,6727,6754,6805,6844,6886,7057,7075,7294,7300,7399,7411,7489,7534,7570,7654,7705,7726,7732,7789,7813,7948,8101,8218,8293,8302,8434,8461,8518,8599,8614,8677,8749,8752,8830,8914,8995] : List ℕ).flatMap (fun c => (List.range 3).map (fun t => c + 19683 * t))).filter (fun c => (List.range 11).all (fun i => 4 ^ c % 177147 / 3 ^ i % 3 != 2)) := by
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

end OMA.R_OeisA259667_conjecture_2_R1_H2_R1_H1_R1_H2_R1
