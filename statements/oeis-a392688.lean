import Mathlib

namespace OMA.S_oeis_a392688

/-- Title: A392688: Decimal expansion of the addend producing the record value of the Hardy–Littlewood constant from Jacobson (1995).
Source: https://oeis.org/A392688
The digits of the specified addend, and the formula for every zero-based digit. -/
theorem main :
    Nat.digits 10 3399714628553118047 =
        [7, 4, 0, 8, 1, 1, 3, 5, 5, 8, 2, 6, 4, 1, 7, 9, 9, 3, 3] ∧
      ∀ (i : ℕ) (hi : i < 19),
        (3399714628553118047 / 10 ^ (18 - i)) % 10 =
          ([3, 3, 9, 9, 7, 1, 4, 6, 2, 8, 5, 5, 3, 1, 1, 8, 0, 4, 7]).get
            ⟨i, hi⟩ := by
  sorry

end OMA.S_oeis_a392688
