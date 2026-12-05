import Mathlib

/-!
# A combinatorial problem - counting the solutions

Source: https://mathoverflow.net/questions/159600
Credit: @bufoproover

A square tile has two possible colors on each side. One color leaves the side
blank; the other is drawn as a segment from the center to the midpoint of
the side. Use each of the 16 possible tiles exactly once to fill a 4 × 4
square, without rotating or reflecting any tile. Every outgoing segment
must continue in the neighboring tile, and no segment may touch the outer
boundary. The stated backtracking count is 652; prove this count.

In the larger puzzle, also allow a segment from the center to each of the
four corners, independently. Use each of the 256 possible tiles exactly once
to fill a 16 × 16 square under the same rules. A diagonal segment must
continue in the opposite direction in the diagonally adjacent tile. For
example, a northwest segment must meet a southeast segment; any northeast
or southwest segments at that corner are matched independently. The source
reports an upper bound of about 3.29 × 10^272 and asks for the exact count.

Rows and columns start at zero and increase southward and eastward,
respectively. Directions are indexed in the order north, south, west, east,
northwest, southeast, northeast, southwest; the 4 × 4 puzzle uses only the
first four. A solution is an assignment to these fixed board positions, not
an equivalence class under rotation or reflection of the board. There is no
connectivity requirement.

The 16 × 16 answer is expressed as an exact integer by digit extraction,
rather than in decimal notation. The base-257 places in an exponent record
one inventory entry per tile and one matching entry per cell and direction.
A matching entry receives the local bit and either the complement of the
opposite bit or, at the boundary, a constant one. The extracted digit is
at the exponent with every entry equal to one.
-/

namespace OMA.S_mo_159600

open scoped BigOperators

abbrev Cell (n : ℕ) := Fin n × Fin n

def offset : ℕ → ℤ × ℤ
  | 0 => (-1, 0)
  | 1 => (1, 0)
  | 2 => (0, -1)
  | 3 => (0, 1)
  | 4 => (-1, -1)
  | 5 => (1, 1)
  | 6 => (-1, 1)
  | _ => (1, -1)

def opposite (d : ℕ) : ℕ :=
  if d % 2 = 0 then d + 1 else d - 1

def neighbor {n : ℕ} (p : Cell n) (d : ℕ) : Option (Cell n) :=
  let r := (p.1.val : ℤ) + (offset d).1
  let c := (p.2.val : ℤ) + (offset d).2
  if h : 0 ≤ r ∧ 0 ≤ c ∧ r.toNat < n ∧ c.toNat < n then
    some (⟨r.toNat, h.2.2.1⟩, ⟨c.toNat, h.2.2.2⟩)
  else
    none

def IsSolution {n k : ℕ} (b : Cell n → Fin k → Bool) : Prop :=
  Function.Bijective b ∧
    ∀ (p : Cell n) (d : Fin k),
      b p d = true ↔
        ∃ (q : Cell n) (e : Fin k),
          neighbor p d.val = some q ∧ e.val = opposite d.val ∧ b q e = true

noncomputable def solutionCount (n k : ℕ) : ℕ := by
  classical
  exact Fintype.card { b : Cell n → Fin k → Bool // IsSolution b }

def diagonalCountValue : ℕ :=
  let base : ℕ := 2 ^ 2049
  let slot (p : Cell 16) (d : ℕ) : ℕ :=
    257 ^ (256 + 8 * (16 * p.1.val + p.2.val) + d)
  let weight (p : Cell 16) (t : Fin 256) : ℕ :=
    257 ^ t.val + (∑ d : Fin 8,
      let bit : ℕ := if Nat.testBit t.val d.val then 1 else 0
      match neighbor p d.val with
      | none => (bit + 1) * slot p d.val
      | some q => bit * slot p d.val + (1 - bit) * slot q (opposite d.val))
  let target : ℕ := ∑ j : Fin (256 + 8 * 256), (257 : ℕ) ^ j.val
  ((∏ p : Cell 16, ∑ t : Fin 256, base ^ weight p t) / base ^ target) % base

def Claim : Prop := solutionCount 4 4 = 652 ∧ solutionCount 16 8 = diagonalCountValue


theorem main : Claim := by
  sorry

end OMA.S_mo_159600
