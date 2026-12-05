import OMAStatements.S_oeis_a261958

/-! Credit: @unserus

For n >= 3, a(n) - a(n-2) is the increment inc(n), which has period 8. Hence
a(n) - a(n-2) = a(n-8) - a(n-10) for n > 10, and the g.f. identity (denominator
(1 - X^2)(1 - X^8)) follows coefficientwise, with the first eleven terms computed. -/

namespace OMAA261958Helpers
open OMA.S_oeis_a261958 PowerSeries

theorem inc8 (m : ℕ) : inc (m + 8) = inc m := by
  unfold inc
  rw [show (m + 8) % 2 = m % 2 by omega, show (m + 8) % 8 = m % 8 by omega]

theorem rec (m : ℕ) : (a (m + 11) : ℤ) = a (m + 9) + a (m + 3) - a (m + 1) := by
  have h1 : a (m + 11) = a (m + 9) + inc (m + 11) := by
    rw [show m + 11 = (m + 8) + 3 by ring]; rfl
  have h2 : a (m + 3) = a (m + 1) + inc (m + 3) := rfl
  have h3 : inc (m + 11) = inc (m + 3) := by rw [show m + 11 = (m + 3) + 8 by ring, inc8]
  rw [h1, h2, h3]
  push_cast
  ring

end OMAA261958Helpers

open OMAA261958Helpers OMA.S_oeis_a261958 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a261958.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 11 := ⟨n - 11, by omega⟩
    rw [show m + 11 - 2 = m + 9 by omega, show m + 11 - 8 = m + 3 by omega,
      show m + 11 - 10 = m + 1 by omega]
    exact rec m
  · have hL : (PowerSeries.mk (fun n => (a n : ℤ)) *
        ((X - 1) ^ 2 * (X + 1) ^ 2 * (X ^ 2 + 1) * (X ^ 4 + 1)) : ℤ⟦X⟧) =
        PowerSeries.mk (fun n => (a n : ℤ)) - X ^ 2 * PowerSeries.mk (fun n => (a n : ℤ))
          - X ^ 8 * PowerSeries.mk (fun n => (a n : ℤ)) + X ^ 10 * PowerSeries.mk (fun n => (a n : ℤ)) := by
      ring
    have hR : (X ^ 10 + 4 * X ^ 9 + 3 * X ^ 8 + 4 * X ^ 7 + 4 * X ^ 6 + 16 * X ^ 5 + 12 * X ^ 4 +
        12 * X ^ 3 + 11 * X ^ 2 + 4 * X + 1 : ℤ⟦X⟧) =
        X ^ 10 + C (4 : ℤ) * X ^ 9 + C (3 : ℤ) * X ^ 8 + C (4 : ℤ) * X ^ 7 + C (4 : ℤ) * X ^ 6
          + C (16 : ℤ) * X ^ 5 + C (12 : ℤ) * X ^ 4 + C (12 : ℤ) * X ^ 3 + C (11 : ℤ) * X ^ 2
          + C (4 : ℤ) * X ^ 1 + X ^ 0 := by
      simp only [map_ofNat]; ring
    rw [hL, hR]
    ext k
    simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_mk, coeff_X_pow]
    rcases Nat.lt_or_ge k 11 with hk | hk
    · interval_cases k <;> decide
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 11 := ⟨k - 11, by omega⟩
      rw [if_pos (by omega : 2 ≤ m + 11), if_pos (by omega : 8 ≤ m + 11), if_pos (by omega : 10 ≤ m + 11),
        if_neg (by omega : ¬ m + 11 = 10), if_neg (by omega : ¬ m + 11 = 9),
        if_neg (by omega : ¬ m + 11 = 8), if_neg (by omega : ¬ m + 11 = 7),
        if_neg (by omega : ¬ m + 11 = 6), if_neg (by omega : ¬ m + 11 = 5),
        if_neg (by omega : ¬ m + 11 = 4), if_neg (by omega : ¬ m + 11 = 3),
        if_neg (by omega : ¬ m + 11 = 2), if_neg (by omega : ¬ m + 11 = 1),
        if_neg (by omega : ¬ m + 11 = 0),
        show m + 11 - 2 = m + 9 by omega, show m + 11 - 8 = m + 3 by omega,
        show m + 11 - 10 = m + 1 by omega]
      have h := rec m
      generalize (a (m + 11) : ℤ) = x11 at *
      generalize (a (m + 9) : ℤ) = x9 at *
      generalize (a (m + 3) : ℤ) = x3 at *
      generalize (a (m + 1) : ℤ) = x1 at *
      linear_combination h
