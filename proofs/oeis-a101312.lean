import OMAStatements.S_oeis_a101312

-- Credit: @yhay81
-- Disproof with the entry's own example, the Wednesday the 8ths (d = 8, w = 2).
-- Both sequences have period 400 (the Gregorian cycle is 146097 days, a whole number of weeks),
-- so a shift k acts as k % 400, and for each residue r < 400 an explicit year witnesses a mismatch.
-- (Between 1901 and 2099 the calendar repeats every 28 years and the shifted patterns agree;
-- the century rule breaks every shift.)

namespace OMA.P_oeis_a101312

open OMA.S_oeis_a101312

theorem isLeap_add (y : ℕ) : isLeap (y + 400) = isLeap y := by
  have h4 : (y + 400) % 4 = y % 4 := by omega
  have h100 : (y + 400) % 100 = y % 100 := by omega
  have h400 : (y + 400) % 400 = y % 400 := by omega
  simp only [isLeap, h4, h100, h400]

theorem daysBeforeMonth_add (y m : ℕ) : daysBeforeMonth (y + 400) m = daysBeforeMonth y m := by
  simp only [daysBeforeMonth, monthLength, isLeap_add]

theorem weekday_add (y m d : ℕ) (hy : 1 ≤ y) : weekday (y + 400) m d = weekday y m d := by
  unfold weekday
  rw [daysBeforeMonth_add]
  unfold daysBeforeYear
  obtain ⟨z, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
  rw [show z + 1 + 400 - 1 = z + 400 by omega, show z + 1 - 1 = z by omega]
  generalize daysBeforeMonth (z + 1) m = c
  generalize d - 1 = e
  have h1 : (z + 400) / 4 = z / 4 + 100 := by omega
  have h2 : (z + 400) / 100 = z / 100 + 4 := by omega
  have h3 : (z + 400) / 400 = z / 400 + 1 := by omega
  have h4 : z / 100 ≤ z / 4 := Nat.div_le_div_left (by norm_num) (by norm_num)
  rw [h1, h2, h3]
  generalize z / 4 = u at h4 ⊢
  generalize z / 100 = v at h4 ⊢
  generalize z / 400 = t
  omega

theorem count_add (y d w : ℕ) (hy : 1 ≤ y) : count (y + 400) d w = count y d w := by
  unfold count
  congr 1
  apply List.filter_congr
  intro i _
  rw [weekday_add y (i + 1) d hy]

theorem count_add_mul (y d w j : ℕ) (hy : 1 ≤ y) : count (y + 400 * j) d w = count y d w := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show y + 400 * (j + 1) = (y + 400 * j) + 400 by ring, count_add _ _ _ (by omega), ih]

theorem count_mod (y d w k : ℕ) (hy : 1 ≤ y) : count (y + k) d w = count (y + k % 400) d w := by
  rw [show y + k = (y + k % 400) + 400 * (k / 400) by omega, count_add_mul _ _ _ _ (by omega)]

def W1 (r : ℕ) : ℕ := [1,2,5,1,1,1,1,1,192,1,1,1,2,2,2,3,1,1,2,5,1,1,1,1,2,3,1,3,1,2,5,1,1,1,1,1,164,1,1,1,2,2,2,3,1,1,2,5,1,1,1,1,2,3,1,3,1,2,5,1,1,1,1,1,136,1,1,1,2,2,2,3,1,1,2,5,1,1,1,1,2,3,1,3,1,2,5,1,1,1,1,1,108,1,1,1,2,2,2,3,1,1,2,5,1,1,1,1,2,3,1,3,1,2,5,1,1,1,1,1,80,1,1,1,2,2,2,3,1,1,2,5,1,1,1,1,2,3,1,3,1,2,5,1,1,1,1,1,52,1,1,1,2,2,2,3,1,1,2,5,1,1,1,1,2,3,1,3,1,2,5,1,1,1,1,1,24,1,1,1,2,2,2,3,1,1,2,5,1,1,1,1,2,3,1,3,1,2,2,5,1,1,1,1,2,3,1,3,1,2,5,1,1,1,1,1,84,1,1,1,2,2,2,3,1,1,2,5,1,1,1,1,2,3,1,3,1,2,5,1,1,1,1,1,56,1,1,1,2,2,2,3,1,1,2,5,1,1,1,1,2,3,1,3,1,2,5,1,1,1,1,1,28,1,1,1,2,2,2,3,1,1,2,5,1,1,1,1,2,3,1,3,1,2,5,1,1,1,1,2,2,3,1,3,1,2,5,1,1,1,1,1,89,1,1,1,2,2,2,3,1,1,2,5,1,1,1,1,2,3,1,3,1,2,5,1,1,1,1,1,61,1,1,1,2,2,2,3,1,1,2,5,1,1,1,1,2,3,1,3,1,2,5,1,1,1,1,1,33,1,1,1,2,2,2,3,1,1,2,5,1,1,1,1,2,3,1,3,1,2,5,1,1,1,1,1,5,1,1,1].getD r 1

def W2 (r : ℕ) : ℕ := [1,2,1,4,1,1,1,1,2,8,1,1,2,1,2,5,1,1,3,1,181,1,1,2,1,2,2,1,1,2,1,4,1,1,1,1,2,8,1,1,2,1,2,5,1,1,3,1,153,1,1,2,1,2,2,1,1,2,1,4,1,1,1,1,2,8,1,1,2,1,2,5,1,1,3,1,125,1,1,2,1,2,2,1,1,2,1,4,1,1,1,1,2,8,1,1,2,1,2,5,1,1,3,1,97,1,1,2,1,2,2,1,1,2,1,4,1,1,1,1,2,8,1,1,2,1,2,5,1,1,3,1,69,1,1,2,1,2,2,1,1,2,1,4,1,1,1,1,2,8,1,1,2,1,2,5,1,1,3,1,41,1,1,2,1,2,2,1,1,2,1,4,1,1,1,1,2,8,1,1,2,1,2,5,1,1,3,1,13,1,1,2,1,2,2,1,1,2,1,2,100,1,1,2,1,2,2,1,1,2,1,4,1,1,1,1,2,8,1,1,2,1,2,5,1,1,3,1,72,1,1,2,1,2,2,1,1,2,1,4,1,1,1,1,2,8,1,1,2,1,2,5,1,1,3,1,44,1,1,2,1,2,2,1,1,2,1,4,1,1,1,1,2,8,1,1,2,1,2,5,1,1,3,1,16,1,1,2,1,2,2,1,1,2,1,4,1,1,1,2,1,2,2,1,1,2,1,4,1,1,1,1,2,8,1,1,2,1,2,5,1,1,3,1,77,1,1,2,1,2,2,1,1,2,1,4,1,1,1,1,2,8,1,1,2,1,2,5,1,1,3,1,49,1,1,2,1,2,2,1,1,2,1,4,1,1,1,1,2,8,1,1,2,1,2,5,1,1,3,1,21,1,1,2,1,2,2,1,1,2,1,4,1,1,1,1,2,4,1,1].getD r 1

theorem check1 : ∀ r < 400, 1 ≤ W1 r ∧ count (1900 + W1 r + r) 8 2 ≠ a (W1 r) := by
  decide +kernel

theorem check2 : ∀ r < 400, 1 ≤ W2 r ∧ a (W2 r + r) ≠ count (1900 + W2 r) 8 2 := by
  decide +kernel

end OMA.P_oeis_a101312

open OMA.S_oeis_a101312 OMA.P_oeis_a101312 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a101312.main) := fun h => by
  obtain ⟨k, hk | hk⟩ := h 8 2 (by norm_num) (by norm_num) (by norm_num)
  · obtain ⟨h1, h2⟩ := check1 (k % 400) (Nat.mod_lt _ (by norm_num))
    apply h2
    rw [← hk _ h1, count_mod _ _ _ k (by omega)]
  · obtain ⟨h1, h2⟩ := check2 (k % 400) (Nat.mod_lt _ (by norm_num))
    apply h2
    rw [← hk _ h1]
    unfold a
    rw [show 1900 + (W2 (k % 400) + k) = (1900 + W2 (k % 400)) + k by ring,
      show 1900 + (W2 (k % 400) + k % 400) = (1900 + W2 (k % 400)) + k % 400 by ring,
      count_mod _ _ _ k (by omega)]
