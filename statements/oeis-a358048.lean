import Mathlib

/-!
# OEIS A358048: Coverage of the square spiral with shared decimal digits

Source: https://oeis.org/A358048

The decimal digit set of zero is {0}. Every new term must
share a digit with each of its already assigned neighbors.
-/

namespace OMA.S_oeis_a358048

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

def digits (x : ℕ) : Finset ℕ :=
  if x = 0 then {0} else (Nat.digits 10 x).toFinset

def Eligible (a : ℕ → ℕ) (n x : ℕ) : Prop :=
  ∀ i < n, a i ≠ x ∧
    (Adjacent (spiralCell i) (spiralCell n) → (digits (a i) ∩ digits x).Nonempty)

theorem main :
    ∃ a : ℕ → ℕ, (∀ n, IsLeast {x | Eligible a n x} (a n)) ∧
      ∀ x : ℕ, x ∈ Set.range a := by
  sorry

end OMA.S_oeis_a358048
