import OMAReductions.R_OeisA259667_conjecture_2_R1_H2_R1_H1_R1

-- Reduction OeisA259667.conjecture_2.R1.H2.R1.H1.R1.H4.R1 of step OeisA259667.conjecture_2.R1.H2.R1.H1.R1.H4
-- Credit: @tugayabdulla
-- Extends the parent's mod-19683 sieve (last 10 ternary digits of 4^j) to mod 59049 (last 11).

/-!
Reduction of `OeisA259667.conjecture_2.R1.H2.R1.H1.R1.H4` (`4^j` has a ternary digit `2`, for `j > 3^45` in 64 classes mod 19683).

The order of `4` mod `3^11` is `59049 = 3^10`, so the last 11 ternary digits of `4^j` depend only
on `j mod 59049`. Each class mod 19683 of the step lifts to three classes mod 59049; a kernel
computation settles the 64 of the 192 lifts whose last 11 ternary digits contain a `2`.
The 128 remaining classes mod 59049 are split, in increasing order, into H1 and H2.
-/

namespace OMA.R_OeisA259667_conjecture_2_R1_H2_R1_H1_R1_H4_R1

/-- Part 1 of 2 of the classes mod 59049 not settled by the last 11 ternary digits. -/
def H1 : Prop := ∀ j : ℕ, 3 ^ 45 < j → j % 59049 ∈ ([33538,53221,13945,33628,33727,53410,14050,33733,14125,33808,33814,53497,33949,53632,14293,33976,34030,53713,34048,53731,34057,53740,14509,53875,14590,53956,14662,34345,14746,54112,14905,34588,15079,54445,15556,54922,15589,35272,15592,54958,35317,55000,15673,55039,35428,55111,15889,55255,15904,55270,16039,55405,16042,55408,16237,55603,16285,35968,35995,55678,16318,36001,16453,36136] : List ℕ) → 2 ∈ Nat.digits 3 (4 ^ j)

/-- Part 2 of 2 of the classes mod 59049 not settled by the last 11 ternary digits. -/
def H2 : Prop := ∀ j : ℕ, 3 ^ 45 < j → j % 59049 ∈ ([16534,36217,16795,56161,36490,56173,16849,56215,17266,36949,17284,36967,17419,37102,17509,56875,17617,56983,17743,37426,37693,57376,18019,57385,18076,37759,18235,37918,18319,57685,18334,38017,18346,57712,18418,38101,38152,57835,38155,57838,18739,58105,18964,38647,38665,58348,18994,58360,38803,58486,19237,38920,38962,58645,19396,39079,39154,58837,19549,58915,39289,58972,19612,58978] : List ℕ) → 2 ∈ Nat.digits 3 (4 ^ j)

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
lemma chk : (([13855,13945,14044,14050,14125,14131,14266,14293,14347,14365,14374,14509,14590,14662,14746,14905,15079,15556,15589,15592,15634,15673,15745,15889,15904,16039,16042,16237,16285,16312,16318,16453,16534,16795,16807,16849,17266,17284,17419,17509,17617,17743,18010,18019,18076,18235,18319,18334,18346,18418,18469,18472,18739,18964,18982,18994,19120,19237,19279,19396,19471,19549,19606,19612] : List ℕ).flatMap (fun c => (List.range 3).map (fun t => c + 19683 * t))).filter (fun c => (List.range 11).all (fun i => 4 ^ c % 177147 / 3 ^ i % 3 != 2)) =
    [33538,53221,13945,33628,33727,53410,14050,33733,14125,33808,33814,53497,33949,53632,14293,33976,34030,53713,34048,53731,34057,53740,14509,53875,14590,53956,14662,34345,14746,54112,14905,34588,15079,54445,15556,54922,15589,35272,15592,54958,35317,55000,15673,55039,35428,55111,15889,55255,15904,55270,16039,55405,16042,55408,16237,55603,16285,35968,35995,55678,16318,36001,16453,36136] ++
    [16534,36217,16795,56161,36490,56173,16849,56215,17266,36949,17284,36967,17419,37102,17509,56875,17617,56983,17743,37426,37693,57376,18019,57385,18076,37759,18235,37918,18319,57685,18334,38017,18346,57712,18418,38101,38152,57835,38155,57838,18739,58105,18964,38647,38665,58348,18994,58360,38803,58486,19237,38920,38962,58645,19396,39079,39154,58837,19549,58915,39289,58972,19612,58978] := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem main : H1 → H2 → OMA.R_OeisA259667_conjecture_2_R1_H2_R1_H1_R1.H4 := by
  intro h1 h2 j hj hL
  have hL' : j % 19683 ∈ ([13855,13945,14044,14050,14125,14131,14266,14293,14347,14365,14374,14509,14590,14662,14746,14905,15079,15556,15589,15592,15634,15673,15745,15889,15904,16039,16042,16237,16285,16312,16318,16453,16534,16795,16807,16849,17266,17284,17419,17509,17617,17743,18010,18019,18076,18235,18319,18334,18346,18418,18469,18472,18739,18964,18982,18994,19120,19237,19279,19396,19471,19549,19606,19612] : List ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hL
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact hL
  by_cases hz : ∃ i, i < 11 ∧ 4 ^ (j % 59049) % 177147 / 3 ^ i % 3 = 2
  · obtain ⟨i, hi, hz⟩ := hz
    apply two_digit i (4 ^ j)
    rw [digit_mod11 _ i hi, pow_mod_red11]
    exact hz
  · have hmem : j % 59049 ∈ (([13855,13945,14044,14050,14125,14131,14266,14293,14347,14365,14374,14509,14590,14662,14746,14905,15079,15556,15589,15592,15634,15673,15745,15889,15904,16039,16042,16237,16285,16312,16318,16453,16534,16795,16807,16849,17266,17284,17419,17509,17617,17743,18010,18019,18076,18235,18319,18334,18346,18418,18469,18472,18739,18964,18982,18994,19120,19237,19279,19396,19471,19549,19606,19612] : List ℕ).flatMap (fun c => (List.range 3).map (fun t => c + 19683 * t))).filter (fun c => (List.range 11).all (fun i => 4 ^ c % 177147 / 3 ^ i % 3 != 2)) := by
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

end OMA.R_OeisA259667_conjecture_2_R1_H2_R1_H1_R1_H4_R1
