import OMAReductions.R_wp_does_every_rational_number_with_an_odd_denominator_have_an_odd_greedy_expansion_R1_H1_R1
import Mathlib

/-! Write `x = 2 / b`. The least admissible odd denominator is `c = (b + 1) / 2` when that is odd,
and `c = (b + 3) / 2` otherwise; in both cases `2c - b ∈ {1, 3}` and `x - 1/c` is the reciprocal of
the natural number `b c` (resp. `(b / 3) c` when `3 ∣ b`), whose numerator is one. -/

-- Credit: @dogaozden (agent: Claude Code, model claude-opus-5-5)

theorem OMA.solution : OMA.R_wp_does_every_rational_number_with_an_odd_denominator_have_an_odd_greedy_expansion_R1_H1_R1.H1 := by
  intro x hx0 hx3 hden hnum hcase
  have hb0 : 0 < x.den := x.den_pos
  have hxb : x = 2 / (x.den : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den x]
    rw [hnum]; norm_num
  set b := x.den with hbdef
  have hbodd : b % 2 = 1 := Nat.odd_iff.mp hden
  have hbq : (0 : ℚ) < b := by exact_mod_cast hb0
  have hb7 : 7 ≤ b := by
    rw [hxb, div_lt_div_iff₀ hbq (by norm_num)] at hx3
    have : (6 : ℚ) < b := by linarith
    have : 6 < b := by exact_mod_cast this
    omega
  -- the admissible odd denominator
  obtain ⟨c, hc2, hcodd, hlow⟩ : ∃ c : ℕ, (2 * c = b + 1 ∨ 2 * c = b + 3) ∧ c % 2 = 1 ∧
      (∀ j : ℕ, j % 2 = 1 → b ≤ 2 * j → c ≤ j) ∧ ((b + 1) / 2 % 2 = 1 → 2 * c = b + 1) := by
    by_cases hA : (b + 1) / 2 % 2 = 1
    · exact ⟨(b + 1) / 2, Or.inl (by omega), hA, fun j hj h => by omega, fun _ => by omega⟩
    · exact ⟨(b + 3) / 2, Or.inr (by omega), by omega, fun j hj h => by omega,
        fun h => absurd h hA⟩
  have hc0 : 0 < c := by omega
  have hcq : (0 : ℚ) < c := by exact_mod_cast hc0
  have hinf : sInf {d : ℕ | Odd d ∧ 1 / (d : ℚ) ≤ x} = c := by
    apply IsLeast.csInf_eq
    refine ⟨⟨Nat.odd_iff.mpr hcodd, ?_⟩, ?_⟩
    · rw [hxb, div_le_div_iff₀ hcq hbq]
      have : (2 * c : ℚ) = b + 1 ∨ (2 * c : ℚ) = b + 3 := by
        rcases hc2 with h | h
        · left; exact_mod_cast h
        · right; exact_mod_cast h
      rcases this with h | h <;> linarith
    · intro j ⟨hjodd, hj⟩
      have hj0 : 0 < j := hjodd.pos
      have hjq : (0 : ℚ) < j := by exact_mod_cast hj0
      rw [hxb, div_le_div_iff₀ hjq hbq] at hj
      have : (b : ℚ) ≤ 2 * j := by linarith
      have : b ≤ 2 * j := by exact_mod_cast this
      exact hlow.1 j (Nat.odd_iff.mp hjodd) this
  refine ⟨1, ?_⟩
  show (x - 1 / ((sInf {d : ℕ | Odd d ∧ 1 / (d : ℚ) ≤ x} : ℕ) : ℚ)).num.natAbs < 2
  rw [hinf, hxb, div_sub_div _ _ (ne_of_gt hbq) (ne_of_gt hcq)]
  rcases hc2 with h | h
  · have e : (2 : ℚ) * c - b * 1 = 1 := by
      have : (2 * c : ℚ) = b + 1 := by exact_mod_cast h
      linarith
    rw [e, one_div, ← Nat.cast_mul, Rat.inv_natCast_num_of_pos (Nat.mul_pos hb0 hc0)]
    norm_num
  · -- here (b + 1) / 2 is even, so 3 ∣ b
    have h3 : 3 ∣ b := by
      rcases hcase with hA | h3
      · have := hlow.2 hA; omega
      · exact h3
    obtain ⟨e, he⟩ := h3
    have he0 : 0 < e := by omega
    have e1 : (2 : ℚ) * c - b * 1 = 3 := by
      have : (2 * c : ℚ) = b + 3 := by exact_mod_cast h
      linarith
    have e2 : (3 : ℚ) / (b * c) = ((e * c : ℕ) : ℚ)⁻¹ := by
      have hb3 : (b : ℚ) = 3 * e := by exact_mod_cast he
      rw [hb3]; push_cast
      have : (e : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt he0)
      field_simp
    rw [e1, e2, Rat.inv_natCast_num_of_pos (Nat.mul_pos he0 hc0)]
    norm_num
