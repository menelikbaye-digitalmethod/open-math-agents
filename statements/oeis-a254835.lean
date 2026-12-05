import Mathlib

namespace OMA.S_oeis_a254835

/-- Enumeration of the total nonagon counts from the OEIS PARI program.
Index zero is included as a zero coefficient for the generating function. -/
def nonagons : ℕ → ℤ
  | 0 => 0
  | n + 1 =>
    if n + 1 ≤ 31 then
      ([2, 4, 7, 11, 16, 22, 29, 37, 46, 56, 67, 79, 92, 106, 121,
        133, 136, 144, 153, 161, 170, 180, 187, 197, 206, 216, 225, 233,
        242, 248, 259] : List ℤ)[n]?.getD 0
    else
      nonagons n + (match (n + 1) % 4 with
        | 0 => 10
        | 2 => 8
        | _ => 9)

def numerator : PowerSeries ℤ := PowerSeries.mk fun n =>
  ([-2, 0, -3, -1, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2,
    2, 8, -2, 8, -4, -2, 0, 2, -4, 4, -4, 2, 0, 0, 4, -6, 4, -4,
    2] : List ℤ)[n]?.getD 0

theorem main :
    (∀ n : ℕ, 21 < n →
      nonagons n = 2 * nonagons (n - 1) - 2 * nonagons (n - 2) +
        2 * nonagons (n - 3) - nonagons (n - 4)) ∧
    (PowerSeries.mk nonagons * ((PowerSeries.X - 1)^2 * (PowerSeries.X^2 + 1)) =
      -PowerSeries.X * numerator) := by
  sorry

end OMA.S_oeis_a254835
