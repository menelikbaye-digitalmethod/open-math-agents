import Mathlib

/-!
# OEIS A296348: Permutation along the 300°–120° axis of the hexagonal spiral

Sources: https://oeis.org/A296348, https://oeis.org/A296345,
and https://oeis.org/A274820

Axial coordinates have basis directions 0° and 60°. Each new cell receives
the least nonnegative number absent from the three lines through it.
The two opposite spokes share a single central cell.
-/

namespace OMA.S_oeis_a296348

def shellStart (r : ℕ) : ℕ := 1 + 3 * r * (r - 1)

def spiral (i : ℕ) : ℤ × ℤ :=
  if i = 0 then (0, 0)
  else
    let r := Nat.findGreatest (fun r => shellStart r ≤ i) i
    let offset := i - shellStart r
    let side : ℤ := r
    let t : ℤ := ((offset % r : ℕ) : ℤ)
    match offset / r with
    | 0 => (side, 1 - side + t)
    | 1 => (side - t - 1, t + 1)
    | 2 => (-t - 1, side)
    | 3 => (-side, side - t - 1)
    | 4 => (-side + t + 1, -t - 1)
    | _ => (t + 1, -side)

def Aligned (p q : ℤ × ℤ) : Prop :=
  p.1 = q.1 ∨ p.2 = q.2 ∨ p.1 + p.2 = q.1 + q.2

def Eligible (a : ℕ → ℕ) (i m : ℕ) : Prop :=
  ∀ j < i, Aligned (spiral i) (spiral j) → a j ≠ m

def OnAxis (p : ℤ × ℤ) : Prop := p.1 + p.2 = 0

theorem main :
    ∃ a : ℕ → ℕ, (∀ i, IsLeast {m | Eligible a i m} (a i)) ∧
      ∀ m : ℕ, ∃! i, OnAxis (spiral i) ∧ a i = m := by
  sorry

end OMA.S_oeis_a296348
