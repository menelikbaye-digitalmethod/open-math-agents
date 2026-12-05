import Mathlib

/-!
# A138099: Irwin's hook-sum conjecture

Source: https://oeis.org/A138099
Credit: @marcusbuffett

A138099 is the irregular triangle `T(k, j) = j + floor(k/2)`, `1 ≤ j ≤ ceiling(k/2)`, read by
rows. Conjecture (Benedict W. J. Irwin, May 14 2016): `a(n) = HookSum(T(n)) - HookSum(T(n-1))`,
where `T(0)` is empty and the tableau `T(n)` adds cells one at a time along the displayed square
spiral (west, south, east, north, with leg lengths 1, 1, 2, 2, 3, 3, ...), and `HookSum` is the
sum of all hook lengths of the diagram.

Coordinates are (horizontal, vertical), with vertical increasing downwards, so that the
ordinary hook of a cell is its arm to the right and its leg below.
-/

namespace OMA.S_oeis_a138099

/-- The source triangle entry, used only at 1 <= k and 1 <= j <= ceil(k/2). -/
def triangleEntry (k j : ℕ) : ℕ := j + k / 2

/-- Number of entries in source rows 1 through k; row 0 is absent. -/
def trianglePrefix (k : ℕ) : ℕ :=
  (Finset.range k).sum (fun i => (i + 2) / 2)

/-- The source's row-flattened sequence, with its one-based offset.
The value at index 0 is deliberately unrestricted and is never used. -/
def IsSourceSequence (a : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ j : ℕ, 1 ≤ j → j ≤ (k + 1) / 2 →
    a (trianglePrefix (k - 1) + j) = triangleEntry k j

/-- Leg directions in the displayed spiral: west, south, east, north. -/
def legDirection (leg : ℕ) : ℤ × ℤ :=
  match leg % 4 with
  | 0 => (-1, 0)
  | 1 => (0, 1)
  | 2 => (1, 0)
  | _ => (0, -1)

/-- A cell position and the number of steps already taken on the current leg. -/
structure WalkState where
  cell : ℤ × ℤ
  leg : ℕ
  used : ℕ

/-- Take one unit step, turning after leg/2 + 1 steps. -/
def advance (s : WalkState) : WalkState :=
  let d := legDirection s.leg
  let p := (s.cell.1 + d.1, s.cell.2 + d.2)
  if s.used + 1 = s.leg / 2 + 1 then
    ⟨p, s.leg + 1, 0⟩
  else
    ⟨p, s.leg, s.used + 1⟩

/-- The first cell is the origin; subsequent cells follow the displayed spiral. -/
def walk : ℕ → WalkState
  | 0 => ⟨(0, 0), 0, 0⟩
  | n + 1 => advance (walk n)

/-- T(0) is empty, and T(n+1) inserts the next cell of the literal unit-step walk. -/
def IsSourceSpiral (T : ℕ → Finset (ℤ × ℤ)) : Prop :=
  T 0 = ∅ ∧ ∀ n : ℕ, T (n + 1) = insert (walk n).cell (T n)

/-- Ordinary right/down hook length: its own cell, its arm, and its leg.
This is used only for c in D when taking the hook sum. -/
def hookLength (D : Finset (ℤ × ℤ)) (c : ℤ × ℤ) : ℕ :=
  1 + (D.filter (fun d => d.2 = c.2 ∧ c.1 < d.1)).card +
    (D.filter (fun d => d.1 = c.1 ∧ c.2 < d.2)).card

/-- The sum of all ordinary hook lengths, including the empty sum 0. -/
def hookSum (D : Finset (ℤ × ℤ)) : ℕ :=
  D.sum (fun c => hookLength D c)

theorem main :
    (∃ a : ℕ → ℕ, IsSourceSequence a) ∧
    (∃ T : ℕ → Finset (ℤ × ℤ), IsSourceSpiral T) ∧
    ∀ (a : ℕ → ℕ) (T : ℕ → Finset (ℤ × ℤ)),
      IsSourceSequence a → IsSourceSpiral T →
        ∀ n : ℕ, 1 ≤ n →
          (a n : ℤ) = (hookSum (T n) : ℤ) - (hookSum (T (n - 1)) : ℤ) := by
  sorry

end OMA.S_oeis_a138099
