import OMAStatements.S_oeis_a191355

namespace OMA.R_oeis_a191355_R1

open OMA.S_oeis_a191355

/-- The first index and the successive gaps, with a separate term for the overflow roots. -/
def H1 : Prop := by
  classical
  exact a 1 = 5 ∧
    ∀ span : ℕ, 1 ≤ span →
      a (span + 1) = a span + (1 + span / 2 - (if span % 3 = 0 then 1 else 0)) +
        ((Finset.Ico (10 ^ span) (10 ^ (span + 1))).filter
          (fun k => IsPal k ∧ IsPal (k ^ 3) ∧ (k % 10 = 7 ∨ k % 10 = 9))).card

/-- A multidigit palindrome with endpoint digit 7 has no palindromic cube. -/
def H2 : Prop := ∀ k : ℕ, 10 ≤ k → k % 10 = 7 → IsPal k → ¬ IsPal (k ^ 3)

/-- A multidigit palindrome with endpoint digit 9 has no palindromic cube. -/
def H3 : Prop := ∀ k : ℕ, 10 ≤ k → k % 10 = 9 → IsPal k → ¬ IsPal (k ^ 3)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a191355.main := by
  classical
  rintro ⟨ha, hstep⟩ h7 h9 n hn
  let formula (i : ℕ) : ℚ :=
    -(-1 : ℚ) ^ i / 8 + A049347 i / 3 + 115 / 24 + (i : ℚ) / 6 + (i : ℚ) ^ 2 / 4
  let lengthCount (i : ℕ) : ℕ := 1 + i / 2 - (if i % 3 = 0 then 1 else 0)
  have negPowSix (i : ℕ) : (-1 : ℚ) ^ i = (-1 : ℚ) ^ (i % 6) := by
    nth_rw 1 [← Nat.mod_add_div i 6]
    rw [pow_add, pow_mul]
    norm_num
  have lengthCount_cast (i : ℕ) :
      (lengthCount i : ℚ) = 1 + ((i / 2 : ℕ) : ℚ) - (if i % 3 = 0 then 1 else 0) := by
    by_cases h : i % 3 = 0
    · simp only [lengthCount, if_pos h]
      rw [Nat.cast_sub (by omega : 1 ≤ 1 + i / 2), Nat.cast_add, Nat.cast_one]
    · simp [lengthCount, h]
  have increment (i : ℕ) : formula (i + 1) - formula i = lengthCount i := by
    rw [lengthCount_cast]
    unfold formula A049347
    rw [negPowSix (i + 1), negPowSix i]
    have h2 : i % 2 = i % 6 % 2 := (Nat.mod_mod_of_dvd i (by decide : 2 ∣ 6)).symm
    have h3 : i % 3 = i % 6 % 3 := (Nat.mod_mod_of_dvd i (by decide : 3 ∣ 6)).symm
    have h3' : (i + 1) % 3 = (i + 1) % 6 % 3 :=
      (Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 6)).symm
    have h6 : (i + 1) % 6 = (i % 6 + 1) % 6 := by omega
    have hd : ((i % 2 : ℕ) : ℚ) + 2 * ((i / 2 : ℕ) : ℚ) = (i : ℚ) := by
      exact_mod_cast Nat.mod_add_div i 2
    rw [h3, h3', h6, h2] at *
    have hb := Nat.mod_lt i (by decide : 0 < 6)
    interval_cases h : i % 6 <;> norm_num [h] at hd ⊢ <;> nlinarith only [hd]
  have step (i : ℕ) (hi : 1 ≤ i) : a (i + 1) = a i + lengthCount i := by
    have he : ((Finset.Ico (10 ^ i) (10 ^ (i + 1))).filter
        (fun k => IsPal k ∧ IsPal (k ^ 3) ∧ (k % 10 = 7 ∨ k % 10 = 9))) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro k hk
      obtain ⟨hrange, hr, hc, hd⟩ := Finset.mem_filter.mp hk
      have hk10 : 10 ≤ k := le_trans
        (by simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 10) hi)
        (Finset.mem_Ico.mp hrange).1
      rcases hd with h | h
      · exact h7 k hk10 h hr hc
      · exact h9 k hk10 h hr hc
    simpa [he, lengthCount] using hstep i hi
  change (a n : ℚ) = formula n
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  clear hn
  induction i with
  | zero =>
    change (a 1 : ℚ) = formula 1
    rw [ha]
    norm_num [formula, A049347]
  | succ i ih =>
    change (a (i + 1) : ℚ) = formula (i + 1) at ih
    change (a (i + 1 + 1) : ℚ) = formula (i + 1 + 1)
    rw [step (i + 1) (by omega), Nat.cast_add, ih]
    linarith only [increment (i + 1)]

end OMA.R_oeis_a191355_R1
