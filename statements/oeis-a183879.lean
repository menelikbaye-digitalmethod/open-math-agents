import Mathlib

/-!
# A183879: Quinary words where every entry is a sum of two other entries mod 5

Source: https://oeis.org/A183879

Number of arrangements of `n + 2` numbers in `0..4` with each number being the
sum modulo 5 of two others (two distinct positions, both different from the
target position). Addition in `Fin 5` is addition modulo 5. Kotešovec's closed
form (for `n ≥ 2`) and Barker's generating function and linear recurrence
(for `n > 9`) are stated below.
-/

namespace OMA.S_oeis_a183879

/-- Every position has two distinct other positions whose letters sum to its letter mod 5. -/
def Valid {m : ℕ} (w : Fin m → Fin 5) : Prop :=
  ∀ i, ∃ j k, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧ w j + w k = w i

instance {m : ℕ} (w : Fin m → Fin 5) : Decidable (Valid w) := by
  unfold Valid
  infer_instance

/-- The count of valid arrangements of length `n + 2`, with the OEIS offset `n ≥ 1`. -/
def a (n : ℕ) : ℕ := (Finset.univ.filter (Valid (m := n + 2))).card

/-- Ordinary generating function, with constant coefficient zero. -/
noncomputable def gf : PowerSeries ℤ :=
  PowerSeries.mk (fun n => if n = 0 then 0 else (a n : ℤ))

theorem main :
    a 1 = 1 ∧
    (∀ n ≥ 2, (a n : ℤ) =
      5 ^ (n + 2) - (10 * (n : ℤ) ^ 2 + 70 * (n : ℤ) + 124) * 2 ^ n +
        2 * (3 * (n : ℤ) + 8) * ((n : ℤ) ^ 2 + 5 * (n : ℤ) + 8)) ∧
    (∀ n : ℕ, 9 < n →
      (a n : ℤ) = 15 * a (n - 1) - 92 * a (n - 2) + 306 * a (n - 3) - 609 * a (n - 4) +
        747 * a (n - 5) - 554 * a (n - 6) + 228 * a (n - 7) - 40 * a (n - 8)) ∧
    gf * ((1 - PowerSeries.X) ^ 4 * (1 - 2 * PowerSeries.X) ^ 3 * (1 - 5 * PowerSeries.X)) =
      PowerSeries.X * (1 + 10 * PowerSeries.X + 538 * PowerSeries.X ^ 2 -
        1960 * PowerSeries.X ^ 3 + 701 * PowerSeries.X ^ 4 + 4706 * PowerSeries.X ^ 5 -
        7204 * PowerSeries.X ^ 6 + 4312 * PowerSeries.X ^ 7 - 960 * PowerSeries.X ^ 8) := by
  sorry

end OMA.S_oeis_a183879
