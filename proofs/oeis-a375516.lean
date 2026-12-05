import OMAStatements.S_oeis_a375516

-- Problem: A375516: a(n) is the denominator of Sum_{k = 1..n} 1 / (k*A374663(k)).
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! The partial sums are S(n) = 1 - 1/D(n) with D(0..10) = 1, 2, 4, 12, 48, 1200, 241200, ...;
each greedy term is checked through `next_eq` (it works, and the term before it does not, so no
smaller one does), and D(10) ends in 5200. -/

namespace OMA.P_oeis_a375516

open OMA.S_oeis_a375516

theorem next_eq (n : ℕ) (s : ℚ) (v : ℕ) (hv : 0 < v)
    (h1 : s + 1 / (((n : ℚ) + 1) * (v : ℚ)) < 1)
    (h2 : v = 1 ∨ 1 ≤ s + 1 / (((n : ℚ) + 1) * ((v - 1 : ℕ) : ℚ))) : next n s = v := by
  classical
  have hex : ∃ a : ℕ, 0 < a ∧ s + 1 / (((n : ℚ) + 1) * (a : ℚ)) < 1 := ⟨v, hv, h1⟩
  unfold next
  rw [dif_pos hex, Nat.find_eq_iff]
  refine ⟨⟨hv, h1⟩, fun b hb ⟨hb0, hlt⟩ => ?_⟩
  rcases h2 with rfl | h2
  · omega
  · have hle : ((b : ℕ) : ℚ) ≤ ((v - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : b ≤ v - 1)
    have hb0' : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb0
    have hpos : (0 : ℚ) < ((n : ℚ) + 1) * (b : ℚ) := by positivity
    have hmono : 1 / (((n : ℚ) + 1) * ((v - 1 : ℕ) : ℚ)) ≤ 1 / (((n : ℚ) + 1) * (b : ℚ)) :=
      one_div_le_one_div_of_le hpos (by gcongr)
    linarith

theorem S0 : S 0 = 1 - 1 / (1 : ℚ) := by
  show (0 : ℚ) = _
  norm_num

theorem S1 : S 1 = 1 - 1 / (2 : ℚ) := by
  have hn : next 0 (S 0) = 2 := by
    rw [S0]
    apply next_eq
    · norm_num
    · norm_num
    · right; norm_num
  have hdef : S 1 = S 0 + 1 / ((((0 : ℕ) : ℚ) + 1) * ((next 0 (S 0) : ℕ) : ℚ)) := rfl
  rw [hdef, hn, S0]
  norm_num

theorem S2 : S 2 = 1 - 1 / (4 : ℚ) := by
  have hn : next 1 (S 1) = 2 := by
    rw [S1]
    apply next_eq
    · norm_num
    · norm_num
    · right; norm_num
  have hdef : S 2 = S 1 + 1 / ((((1 : ℕ) : ℚ) + 1) * ((next 1 (S 1) : ℕ) : ℚ)) := rfl
  rw [hdef, hn, S1]
  norm_num

theorem S3 : S 3 = 1 - 1 / (12 : ℚ) := by
  have hn : next 2 (S 2) = 2 := by
    rw [S2]
    apply next_eq
    · norm_num
    · norm_num
    · right; norm_num
  have hdef : S 3 = S 2 + 1 / ((((2 : ℕ) : ℚ) + 1) * ((next 2 (S 2) : ℕ) : ℚ)) := rfl
  rw [hdef, hn, S2]
  norm_num

theorem S4 : S 4 = 1 - 1 / (48 : ℚ) := by
  have hn : next 3 (S 3) = 4 := by
    rw [S3]
    apply next_eq
    · norm_num
    · norm_num
    · right; norm_num
  have hdef : S 4 = S 3 + 1 / ((((3 : ℕ) : ℚ) + 1) * ((next 3 (S 3) : ℕ) : ℚ)) := rfl
  rw [hdef, hn, S3]
  norm_num

theorem S5 : S 5 = 1 - 1 / (1200 : ℚ) := by
  have hn : next 4 (S 4) = 10 := by
    rw [S4]
    apply next_eq
    · norm_num
    · norm_num
    · right; norm_num
  have hdef : S 5 = S 4 + 1 / ((((4 : ℕ) : ℚ) + 1) * ((next 4 (S 4) : ℕ) : ℚ)) := rfl
  rw [hdef, hn, S4]
  norm_num

theorem S6 : S 6 = 1 - 1 / (241200 : ℚ) := by
  have hn : next 5 (S 5) = 201 := by
    rw [S5]
    apply next_eq
    · norm_num
    · norm_num
    · right; norm_num
  have hdef : S 6 = S 5 + 1 / ((((5 : ℕ) : ℚ) + 1) * ((next 5 (S 5) : ℕ) : ℚ)) := rfl
  rw [hdef, hn, S5]
  norm_num

theorem S7 : S 7 = 1 - 1 / (9696481200 : ℚ) := by
  have hn : next 6 (S 6) = 34458 := by
    rw [S6]
    apply next_eq
    · norm_num
    · norm_num
    · right; norm_num
  have hdef : S 7 = S 6 + 1 / ((((6 : ℕ) : ℚ) + 1) * ((next 6 (S 6) : ℕ) : ℚ)) := rfl
  rw [hdef, hn, S6]
  norm_num

theorem S8 : S 8 = 1 - 1 / (11752718467440661200 : ℚ) := by
  have hn : next 7 (S 7) = 1212060151 := by
    rw [S7]
    apply next_eq
    · norm_num
    · norm_num
    · right; norm_num
  have hdef : S 8 = S 7 + 1 / ((((7 : ℕ) : ℚ) + 1) * ((next 7 (S 7) : ℕ) : ℚ)) := rfl
  rw [hdef, hn, S7]
  norm_num

theorem S9 : S 9 = 1 - 1 / (15347376819435640471203267700016821200 : ℚ) := by
  have hn : next 8 (S 8) = 1305857607493406801 := by
    rw [S8]
    apply next_eq
    · norm_num
    · norm_num
    · right; norm_num
  have hdef : S 9 = S 8 + 1 / ((((8 : ℕ) : ℚ) + 1) * ((next 8 (S 8) : ℕ) : ℚ)) := rfl
  rw [hdef, hn, S8]
  norm_num

theorem S10 : S 10 = 1 - 1 / (23554197523775043569951631809272942045755944094320810352530343995293765200 : ℚ) := by
  have hn : next 9 (S 9) = 1534737681943564047120326770001682121 := by
    rw [S9]
    apply next_eq
    · norm_num
    · norm_num
    · right; norm_num
  have hdef : S 10 = S 9 + 1 / ((((9 : ℕ) : ℚ) + 1) * ((next 9 (S 9) : ℕ) : ℚ)) := rfl
  rw [hdef, hn, S9]
  norm_num

end OMA.P_oeis_a375516

open OMA.S_oeis_a375516 OMA.P_oeis_a375516 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a375516.main) := by
  intro h
  have h10 := h 10 (by norm_num)
  have hS : S 10 = ((23554197523775043569951631809272942045755944094320810352530343995293765199 : ℤ) : ℚ) / ((23554197523775043569951631809272942045755944094320810352530343995293765200 : ℤ) : ℚ) := by
    rw [S10]
    push_cast
    norm_num
  have hden : (S 10).den = 23554197523775043569951631809272942045755944094320810352530343995293765200 := by
    rw [hS]
    have h := Rat.den_div_eq_of_coprime (a := (23554197523775043569951631809272942045755944094320810352530343995293765199 : ℤ)) (b := (23554197523775043569951631809272942045755944094320810352530343995293765200 : ℤ))
      (by norm_num) (by norm_num)
    exact_mod_cast h
  unfold a at h10
  rw [hden] at h10
  norm_num at h10
