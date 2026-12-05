import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Nat.Nth

/-!
# OEIS A084644 — Density records for equal circles packed in a circle

Source: https://oeis.org/A084644
Table: https://oeis.org/A084644/b084644.txt
Credit: @saladasa

The outer circle is normalized to radius one. For `m` discs of common
radius `r`, their total area divided by the outer area is `m * r^2`.
A record strictly exceeds the optimal density for every smaller count
greater than one. The table starts at index one and designates entries
6 through 85 as conjectural.
-/

namespace OMA.S_oeis_a084644

def feasibleDensities (m : ℕ) : Set ℝ :=
  {d | ∃ (r : ℝ) (c : Fin m → ℂ), 0 < r ∧
    (∀ i, ‖c i‖ + r ≤ 1) ∧
    (∀ i j, i ≠ j → 2 * r ≤ dist (c i) (c j)) ∧
    d = (m : ℝ) * r ^ 2}

noncomputable def optimalDensity (m : ℕ) : ℝ :=
  sSup (feasibleDensities m)

def IsRecord (m : ℕ) : Prop :=
  1 < m ∧ ∀ k : ℕ, 1 < k → k < m → optimalDensity k < optimalDensity m

def listedRecords : List ℕ :=
  [2, 3, 4, 7, 19, 37, 55, 85, 121, 147, 148, 150, 151, 187, 188, 190, 191,
   192, 193, 198, 199, 235, 241, 264, 267, 269, 270, 291, 292, 293, 294, 295,
   343, 346, 347, 348, 349, 408, 409, 412, 414, 415, 417, 418, 419, 420, 421,
   481, 499, 564, 565, 649, 689, 690, 721, 724, 730, 745, 783, 823, 845,
   846, 847, 911, 912, 913, 1015, 1027, 1303, 1304, 1415, 1416, 1418, 1419,
   1420, 1434, 1436, 1468, 1469, 1474, 1475, 1476, 1477, 1482, 1491]

theorem main : ∀ n m : ℕ, 5 < n →
    listedRecords[n - 1]? = some m → Nat.nth IsRecord (n - 1) = m := by
  sorry

end OMA.S_oeis_a084644
