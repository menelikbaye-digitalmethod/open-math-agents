import Mathlib

/-!
# OEIS A327332: Concave pentagon toothpick sequence, starting with a V-toothpick

Source: https://oeis.org/A327332
Credit: Omar E. Pol

On the infinite triangular grid (identified with `ℤ × ℤ` via basis vectors
`e₁ = (0, 1)` pointing vertically upward and `e₂ = (√3/2, 1/2)` at 30 degrees above horizontal):
- An I-toothpick centered at `(x, y)` consists of two vertical unit segments meeting at `(x, y)`,
  with endpoints `(x, y + 1)` and `(x, y - 1)`.
- A V-toothpick centered at `(x, y)` consists of two unit segments forming a gable roof directed
  upward, with endpoints `(x - 1, y)` (down-left) and `(x + 1, y - 1)` (down-right).

At stage 0 there are no toothpicks. At stage 1 a single toothpick is placed at `(0, 0)`
(a V-toothpick for A327332; an I-toothpick for A327330). At each subsequent stage `n + 1`,
a toothpick of the alternating type is placed at every free end of the structure (every grid
vertex touched as an endpoint by exactly one toothpick so far, and never as a center).
The sequence counts the total number of V-toothpicks and I-toothpicks after `n` stages.

Conjecture (A327332): `a(2^k) = A327330(2^k)` for all `k ≥ 0`.
-/

namespace OMA.S_oeis_a327332

/-- The two types of composite toothpicks on the triangular grid:
vertical I-toothpicks and upward-pointing V-toothpicks. -/
inductive ToothpickKind
  | I
  | V
  deriving DecidableEq

/-- The alternating toothpick type. -/
def ToothpickKind.swap : ToothpickKind → ToothpickKind
  | .I => .V
  | .V => .I

/-- The two endpoints of a toothpick of kind `k` centered at `c` on the triangular grid `ℤ × ℤ`. -/
def endpoints (k : ToothpickKind) (c : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  match k with
  | .I => {(c.1, c.2 + 1), (c.1, c.2 - 1)}
  | .V => {(c.1 - 1, c.2), (c.1 + 1, c.2 - 1)}

/-- State of the toothpick cellular automaton after a given number of stages:
`occupied` is the set of all grid vertices touched so far (as centers or endpoints),
`free` is the set of exposed endpoints, and `count` is the total number of toothpicks placed. -/
structure State where
  occupied : Finset (ℤ × ℤ)
  free : Finset (ℤ × ℤ)
  count : ℕ

/-- Advance the automaton by one stage, placing toothpicks of kind `k` at `centers`. -/
def step (k : ToothpickKind) (centers : Finset (ℤ × ℤ)) (s : State) : State :=
  let newEndpoints := centers.biUnion (endpoints k)
  let newFree := newEndpoints.filter fun p =>
    p ∉ s.occupied ∧ p ∉ centers ∧ (centers.filter fun c => p ∈ endpoints k c).card = 1
  { occupied := s.occupied ∪ centers ∪ newEndpoints
    free := newFree
    count := s.count + centers.card }

/-- The state after `n` stages, starting with a toothpick of kind `start` at stage 1
and alternating kinds at each subsequent stage. -/
def run (start : ToothpickKind) : ℕ → State
  | 0 => { occupied := ∅, free := ∅, count := 0 }
  | 1 => step start {(0, 0)} { occupied := ∅, free := ∅, count := 0 }
  | n + 2 =>
    let prev := run start (n + 1)
    let k := if (n + 2) % 2 = 1 then start else start.swap
    step k prev.free prev

/-- OEIS A327332: total number of toothpicks after `n` stages, starting with a V-toothpick. -/
def a327332 (n : ℕ) : ℕ := (run .V n).count

/-- OEIS A327330: total number of toothpicks after `n` stages, starting with an I-toothpick. -/
def a327330 (n : ℕ) : ℕ := (run .I n).count

theorem main : ∀ k : ℕ, a327332 (2 ^ k) = a327330 (2 ^ k) := by
  sorry

end OMA.S_oeis_a327332
