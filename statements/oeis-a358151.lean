import Mathlib

/-!
# OEIS A358151: Coverage of the eight-neighbor sum spiral

Source: https://oeis.org/A358151

At each cell, the sum comprises the eight surrounding cells.
The lexicographic order is by magnitude, with a positive integer
preceding its negative at equal magnitude.
-/

namespace OMA.S_oeis_a358151

def spiralRadius (n : ℕ) : ℕ :=
  (Nat.sqrt n + 1) / 2

def spiralCell (n : ℕ) : ℤ × ℤ :=
  if n = 0 then (0, 0)
  else
    let r := spiralRadius n
    let k : ℕ := n - (2 * r - 1) ^ 2
    let radius : ℤ := r
    let step : ℤ := k
    if k < 2 * r then (radius, 1 - radius + step)
    else if k < 4 * r then (3 * radius - 1 - step, radius)
    else if k < 6 * r then (-radius, 5 * radius - 1 - step)
    else (1 - 7 * radius + step, -radius)

def Adjacent (u v : ℤ × ℤ) : Prop :=
  u ≠ v ∧ |u.1 - v.1| ≤ 1 ∧ |u.2 - v.2| ≤ 1

def priority (z : ℤ) : ℕ :=
  2 * z.natAbs + if z < 0 then 1 else 0

def IsSumSpiral (a : ℕ → ℤ) : Prop :=
  Function.Injective a ∧
    ∀ n : ℕ, ∃ neighbors : Finset ℕ,
      (∀ i, i ∈ neighbors ↔ Adjacent (spiralCell i) (spiralCell n)) ∧
      a n = neighbors.sum a

theorem main :
    ∃ a : ℕ → ℤ, IsSumSpiral a ∧
      (∀ b : ℕ → ℤ, IsSumSpiral b → ∀ n : ℕ,
        (∀ i < n, a i = b i) → priority (a n) ≤ priority (b n)) ∧
      ∀ x : ℤ, x ∈ Set.range a := by
  sorry

end OMA.S_oeis_a358151
