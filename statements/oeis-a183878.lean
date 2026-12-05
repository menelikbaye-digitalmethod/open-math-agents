import Mathlib

/-!
# A183878: Quaternary words where every entry is a sum of two other entries mod 4

Source: https://oeis.org/A183878

Number of arrangements of `n + 2` numbers in `0..3` with each number being the
sum modulo 4 of two others (two distinct positions, both different from the
target position). Addition in `Fin 4` is addition modulo 4. Kotešovec's closed
form (for `n ≥ 3`) and Barker's generating function and linear recurrence
(for `n > 9`) are stated below.
-/

namespace OMA.S_oeis_a183878

/-- Every position has two distinct other positions whose letters sum to its letter mod 4. -/
def Valid {m : ℕ} (w : Fin m → Fin 4) : Prop :=
  ∀ i, ∃ j k, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧ w j + w k = w i

instance {m : ℕ} (w : Fin m → Fin 4) : Decidable (Valid w) := by
  unfold Valid
  infer_instance

/-- The count of valid arrangements of length `n + 2`, with the OEIS offset `n ≥ 1`. -/
def a (n : ℕ) : ℕ := (Finset.univ.filter (Valid (m := n + 2))).card

/-- Ordinary generating function, with constant coefficient zero. -/
noncomputable def gf : PowerSeries ℤ :=
  PowerSeries.mk (fun n => if n = 0 then 0 else (a n : ℤ))

theorem main :
    a 1 = 4 ∧
    a 2 = 35 ∧
    (∀ n ≥ 3, (a n : ℤ) =
      4 ^ (n + 2) - (2 * (n : ℤ) + 7) * 2 ^ (n + 2) - 2 * (n : ℤ) ^ 3 - 9 * (n : ℤ) ^ 2 -
        10 * (n : ℤ) + 3) ∧
    (∀ n : ℕ, 9 < n →
      (a n : ℤ) = 12 * a (n - 1) - 58 * a (n - 2) + 148 * a (n - 3) - 217 * a (n - 4) +
        184 * a (n - 5) - 84 * a (n - 6) + 16 * a (n - 7)) ∧
    gf * ((1 - PowerSeries.X) ^ 4 * (1 - 2 * PowerSeries.X) ^ 2 * (1 - 4 * PowerSeries.X)) =
      PowerSeries.X * (4 - 13 * PowerSeries.X + 258 * PowerSeries.X ^ 2 -
        1087 * PowerSeries.X ^ 3 + 1318 * PowerSeries.X ^ 4 + 444 * PowerSeries.X ^ 5 -
        2040 * PowerSeries.X ^ 6 + 1536 * PowerSeries.X ^ 7 - 384 * PowerSeries.X ^ 8) := by
  sorry

end OMA.S_oeis_a183878
