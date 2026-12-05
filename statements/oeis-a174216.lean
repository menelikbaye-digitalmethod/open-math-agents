import Mathlib

/-!
# OEIS A174216: Successive-ratio limit for a Shevelev recurrence

Source: https://oeis.org/A174216
Underlying recurrence: https://oeis.org/A174214

The auxiliary recurrence starts at index nine with value fourteen.
The initial term fifteen is prescribed separately. Later terms
enumerate the indices above fifteen that meet the equation.
-/

namespace OMA.S_oeis_a174216

def auxiliary : ℕ → ℕ
  | 0 => 14
  | k + 1 =>
    let n := k + 10
    let previous := auxiliary k
    let other := if n % 2 = 0 then n - 2 else n
    if Nat.Coprime previous other then previous + 1 else 2 * n - 4

def Eligible (n : ℕ) : Prop :=
  n = 15 ∨ (15 < n ∧ 2 * auxiliary (n - 9) = 3 * (n - 1))

theorem main :
    ∃ a : ℕ → ℕ, a 0 = 15 ∧ StrictMono a ∧ Set.range a = {n | Eligible n} ∧
      Filter.Tendsto (fun k : ℕ => (a (k + 1) : ℝ) / a k)
        Filter.atTop (nhds 2) := by
  sorry

end OMA.S_oeis_a174216

