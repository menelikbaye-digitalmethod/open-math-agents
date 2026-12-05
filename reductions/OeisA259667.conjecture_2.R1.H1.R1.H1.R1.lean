import OMAReductions.R_OeisA259667_conjecture_2_R1_H1_R1

/-!
Reduction OeisA259667.conjecture_2.R1.H1.R1.H1.R1 of step OeisA259667.conjecture_2.R1.H1.R1.H1
(`4^j` has a ternary digit `2` for `3^15 ≤ j ≤ 3^45` with `j ≡ 1, 4 (mod 9)`).

The order of `4` modulo `3^10` is `19683 = 3^9`, so the residue `4^j mod 3^10` (the last ten
ternary digits of `4^j`) depends only on `j mod 19683`, and `9 ∣ 19683`, so `j mod 9` is a function of
the class. The 4374 classes with `j ≡ 1, 4 (mod 9)`: a kernel computation shows that for
4118 of them these ten digits already contain a `2`, which settles those classes outright
(about 94 percent). The 256 remaining classes are split, in increasing order, into
H1 to H4.
-/

namespace OMA.R_OeisA259667_conjecture_2_R1_H1_R1_H1_R1

/-- The first 64 of the 256 classes mod 19683 not settled by the last ten ternary digits. -/
def H1 : Prop := ∀ j : ℕ, 3 ^ 15 ≤ j → j ≤ 3 ^ 45 → (j % 9 = 1 ∨ j % 9 = 4) → j % 19683 ∈ ([1, 4, 13, 121, 166, 280, 364, 436, 496, 514, 523, 595, 730, 739, 823, 838, 850, 922, 973, 1003,
    1093, 1165, 1225, 1228, 1243, 1468, 1624, 1657, 1732, 1741, 1783, 1873, 1900, 2038, 2053, 2116,
    2188, 2191, 2269, 2353, 2467, 2551, 2623, 2683, 2782, 2917, 2944, 3163, 3190, 3280, 3352, 3412,
    3415, 3433, 3568, 3658, 3673, 3685, 3844, 3919, 4060, 4225, 4414, 4456] : List ℕ) →
  2 ∈ Nat.digits 3 (4 ^ j)

/-- The second 64 of the 256 classes mod 19683 not settled by the last ten ternary digits. -/
def H2 : Prop := ∀ j : ℕ, 3 ^ 15 ≤ j → j ≤ 3 ^ 45 → (j % 9 = 1 ∨ j % 9 = 4) → j % 19683 ∈ ([4468, 4483, 4567, 4618, 4888, 5113, 5131, 5212, 5224, 5347, 5350, 5545, 5620, 5626, 5755, 5761,
    5845, 5860, 5872, 6115, 6274, 6427, 6490, 6562, 6565, 6601, 6655, 6670, 6727, 6754, 6805, 6844,
    6886, 7057, 7075, 7294, 7300, 7399, 7411, 7489, 7534, 7570, 7654, 7705, 7726, 7732, 7789, 7813,
    7948, 8101, 8218, 8293, 8302, 8434, 8461, 8518, 8599, 8614, 8677, 8749, 8752, 8830, 8914, 8995] : List ℕ) →
  2 ∈ Nat.digits 3 (4 ^ j)

/-- The third 64 of the 256 classes mod 19683 not settled by the last ten ternary digits. -/
def H3 : Prop := ∀ j : ℕ, 3 ^ 15 ≤ j → j ≤ 3 ^ 45 → (j % 9 = 1 ∨ j % 9 = 4) → j % 19683 ∈ ([9031, 9073, 9244, 9328, 9481, 9505, 9676, 9757, 9841, 9892, 9913, 9976, 9994, 10129, 10219,
    10288, 10405, 10480, 10621, 10705, 10723, 10786, 10858, 10948, 10975, 11017, 11029, 11044,
    11056, 11128, 11179, 11182, 11458, 11515, 11692, 11758, 11857, 12106, 12178, 12181, 12187,
    12316, 12322, 12403, 12406, 12559, 12718, 12910, 13045, 13135, 13162, 13216, 13231, 13243,
    13315, 13366, 13402, 13405, 13447, 13486, 13558, 13645, 13717, 13852] : List ℕ) →
  2 ∈ Nat.digits 3 (4 ^ j)

/-- The fourth 64 of the 256 classes mod 19683 not settled by the last ten ternary digits. -/
def H4 : Prop := ∀ j : ℕ, 3 ^ 15 ≤ j → j ≤ 3 ^ 45 → (j % 9 = 1 ∨ j % 9 = 4) → j % 19683 ∈ ([13855, 13945, 14044, 14050, 14125, 14131, 14266, 14293, 14347, 14365, 14374, 14509, 14590,
    14662, 14746, 14905, 15079, 15556, 15589, 15592, 15634, 15673, 15745, 15889, 15904, 16039,
    16042, 16237, 16285, 16312, 16318, 16453, 16534, 16795, 16807, 16849, 17266, 17284, 17419,
    17509, 17617, 17743, 18010, 18019, 18076, 18235, 18319, 18334, 18346, 18418, 18469, 18472,
    18739, 18964, 18982, 18994, 19120, 19237, 19279, 19396, 19471, 19549, 19606, 19612] : List ℕ) →
  2 ∈ Nat.digits 3 (4 ^ j)

lemma digit_two (i : ℕ) : ∀ x : ℕ, x / 3 ^ i % 3 = 2 → 2 ∈ Nat.digits 3 x := by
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
set_option maxHeartbeats 4000000 in
lemma chk : (List.range 19683).filter (fun c => (c % 9 == 1 || c % 9 == 4) &&
    (List.range 10).all (fun i => 4 ^ c % 59049 / 3 ^ i % 3 != 2)) =
    [1, 4, 13, 121, 166, 280, 364, 436, 496, 514, 523, 595, 730, 739, 823, 838, 850, 922, 973, 1003,
    1093, 1165, 1225, 1228, 1243, 1468, 1624, 1657, 1732, 1741, 1783, 1873, 1900, 2038, 2053, 2116,
    2188, 2191, 2269, 2353, 2467, 2551, 2623, 2683, 2782, 2917, 2944, 3163, 3190, 3280, 3352, 3412,
    3415, 3433, 3568, 3658, 3673, 3685, 3844, 3919, 4060, 4225, 4414, 4456] ++
    [4468, 4483, 4567, 4618, 4888, 5113, 5131, 5212, 5224, 5347, 5350, 5545, 5620, 5626, 5755, 5761,
    5845, 5860, 5872, 6115, 6274, 6427, 6490, 6562, 6565, 6601, 6655, 6670, 6727, 6754, 6805, 6844,
    6886, 7057, 7075, 7294, 7300, 7399, 7411, 7489, 7534, 7570, 7654, 7705, 7726, 7732, 7789, 7813,
    7948, 8101, 8218, 8293, 8302, 8434, 8461, 8518, 8599, 8614, 8677, 8749, 8752, 8830, 8914, 8995] ++
    [9031, 9073, 9244, 9328, 9481, 9505, 9676, 9757, 9841, 9892, 9913, 9976, 9994, 10129, 10219,
    10288, 10405, 10480, 10621, 10705, 10723, 10786, 10858, 10948, 10975, 11017, 11029, 11044,
    11056, 11128, 11179, 11182, 11458, 11515, 11692, 11758, 11857, 12106, 12178, 12181, 12187,
    12316, 12322, 12403, 12406, 12559, 12718, 12910, 13045, 13135, 13162, 13216, 13231, 13243,
    13315, 13366, 13402, 13405, 13447, 13486, 13558, 13645, 13717, 13852] ++
    [13855, 13945, 14044, 14050, 14125, 14131, 14266, 14293, 14347, 14365, 14374, 14509, 14590,
    14662, 14746, 14905, 15079, 15556, 15589, 15592, 15634, 15673, 15745, 15889, 15904, 16039,
    16042, 16237, 16285, 16312, 16318, 16453, 16534, 16795, 16807, 16849, 17266, 17284, 17419,
    17509, 17617, 17743, 18010, 18019, 18076, 18235, 18319, 18334, 18346, 18418, 18469, 18472,
    18739, 18964, 18982, 18994, 19120, 19237, 19279, 19396, 19471, 19549, 19606, 19612] := by
  decide +kernel

lemma mod9 (n : ℕ) : n % 19683 % 9 = n % 9 := Nat.mod_mod_of_dvd n (by norm_num)

set_option maxRecDepth 100000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA259667_conjecture_2_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 j hlo hhi h9
  by_cases hz : ∃ i, i < 10 ∧ 4 ^ (j % 19683) % 59049 / 3 ^ i % 3 = 2
  · obtain ⟨i, hi, hz⟩ := hz
    apply digit_two i (4 ^ j)
    rw [digit_mod _ i hi, pow_mod_red]
    exact hz
  · have hmem : j % 19683 ∈ (List.range 19683).filter (fun c => (c % 9 == 1 || c % 9 == 4) &&
    (List.range 10).all (fun i => 4 ^ c % 59049 / 3 ^ i % 3 != 2)) := by
      rw [List.mem_filter, List.mem_range]
      refine ⟨Nat.mod_lt _ (by norm_num), ?_⟩
      rw [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, beq_iff_eq, mod9]
      refine ⟨h9, ?_⟩
      intro i hi
      rw [List.mem_range] at hi
      simpa [bne_iff_ne] using fun h => hz ⟨i, hi, h⟩
    rw [chk] at hmem
    rcases List.mem_append.mp hmem with hmem | m4
    · rcases List.mem_append.mp hmem with hmem | m3
      · rcases List.mem_append.mp hmem with m1 | m2
        · exact h1 j hlo hhi h9 m1
        · exact h2 j hlo hhi h9 m2
      · exact h3 j hlo hhi h9 m3
    · exact h4 j hlo hhi h9 m4

end OMA.R_OeisA259667_conjecture_2_R1_H1_R1_H1_R1
