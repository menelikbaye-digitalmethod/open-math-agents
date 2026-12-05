import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Order.Bounds.Basic

/-!
# A257338: Every integer greater than one occurs in the four coprime spiral arms

Source: https://oeis.org/A257338 (N. J. A. Sloane)
Arm diagram: https://oeis.org/A257335/a257335.png
Tables: OEIS A257335 through A257338
Credit: @Alienchisel

Place 2, 3, 4, and 5 clockwise around the center of a unit square.
Each arm takes steps in directions rotated from east, south, west, and north,
in successive runs of lengths 1, 3, 5, 7, and so on. Extend the arms in order
2, 3, 4, 5. Each new cell receives the least unused integer greater than
1 that is coprime to all previously filled neighbors sharing an edge.
-/

namespace OMA.S_oeis_a257338

/-- The arm starting at 2 turns after each odd-length run. -/
def basePosition : ℕ → ℤ × ℤ
  | 0 => (0, 0)
  | k + 1 =>
    let (x, y) := basePosition k
    match Nat.sqrt k % 4 with
    | 0 => (x + 1, y)
    | 1 => (x, y - 1)
    | 2 => (x - 1, y)
    | _ => (x, y + 1)

/-- Rotate the base arm about the point halfway between the four starting cells. -/
def position (n : ℕ) : ℤ × ℤ :=
  let (x, y) := basePosition (n / 4)
  match n % 4 with
  | 0 => (x, y)
  | 1 => (y, -x - 1)
  | 2 => (-x - 1, -y - 1)
  | _ => (-y - 1, x)

def Adjacent (u v : ℤ × ℤ) : Prop :=
  (u.1 - v.1).natAbs + (u.2 - v.2).natAbs = 1

def Eligible (a : ℕ → ℕ) (n v : ℕ) : Prop :=
  1 < v ∧ (∀ j < n, a j ≠ v) ∧
    ∀ j < n, Adjacent (position j) (position n) → Nat.Coprime v (a j)

theorem main :
    ∃ a : ℕ → ℕ, a 0 = 2 ∧ a 1 = 3 ∧ a 2 = 4 ∧ a 3 = 5 ∧
      (∀ n : ℕ, 4 ≤ n → IsLeast {v : ℕ | Eligible a n v} (a n)) ∧
      ∀ v : ℕ, 1 < v → ∃ n : ℕ, a n = v := by
  sorry

end OMA.S_oeis_a257338
