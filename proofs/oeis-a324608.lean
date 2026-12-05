import OMAStatements.S_oeis_a324608

open OMA.S_oeis_a324608 in
theorem OMA.solution : type_of% @OMA.S_oeis_a324608.main := by
  have appendBit (m b : ℕ) (hb : b ≤ 1) : ones (2 * m + b) = ones m + b := by
    by_cases h : m = 0 ∧ b = 0
    · simp [h.1, h.2]
    rw [show 2 * m + b = b + 2 * m by omega, ones,
      Nat.digits_add 2 (by decide) b m (by omega) (by omega)]
    rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;> simp [ones]
  have bit0 (m : ℕ) : ones (2 * m) = ones m := by simpa using appendBit m 0 (by decide)
  have bit1 (m : ℕ) : ones (2 * m + 1) = ones m + 1 := appendBit m 1 (by decide)
  -- Carrying through trailing ones can increase the number of ones by at most one.
  have carry (m : ℕ) : ones (m + 1) ≤ ones m + 1 := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
      · rw [bit1, bit0]
      · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, bit0, bit1]
        have := ih k (by omega)
        omega
  have step (p b c : ℕ) (hb : b ≤ 1) (hc : c ≤ 1) :
      ones (p + b) ≤ ones (2 * p + b + c) := by
    rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
    · simpa only [Nat.add_zero, appendBit _ _ hc] using Nat.le_add_right (ones p) c
    · rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
      · simpa only [Nat.add_zero, bit1] using carry p
      · rw [show 2 * p + 1 + 1 = 2 * (p + 1) by omega, bit0]
  have next (q : List ℕ) : nextBit q ≤ 1 := by unfold nextBit; split <;> decide
  apply monotone_nat_of_le_succ
  intro n
  rcases n with _ | _ | n
  · decide +kernel
  · decide +kernel
  · exact step _ _ _ (next _) (next _)
