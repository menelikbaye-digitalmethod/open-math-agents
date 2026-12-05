import Mathlib

/-!
# Coverage of the four coprime spiral arms

Source: https://oeis.org/A257329 and the linked diagram
https://oeis.org/A257321/a257321_1.png (bottom panel).
Credit: @OriRune
-/
namespace OMA.S_oeis_a257329

/-- Successive cells on the arm starting at 2. Coordinates increase to the
right and down. The runs have lengths 1, 3, 5, 7, ... between successive squares. -/
def firstArm : ℕ → ℤ × ℤ
  | 0 => (0, 0)
  | t + 1 =>
    let (x, y) := firstArm t
    match t.sqrt % 4 with
    | 0 => (x + 1, y)
    | 1 => (x, y + 1)
    | 2 => (x - 1, y)
    | _ => (x, y - 1)

/-- Interleave the four rotations about the center of the initial cells. -/
def cell (n : ℕ) : ℤ × ℤ :=
  let (x, y) := firstArm (n / 4)
  match n % 4 with
  | 0 => (x, y)
  | 1 => (-y, x + 1)
  | 2 => (-x - 1, 1 - y)
  | _ => (y - 1, -x)

/-- A new value is unused throughout the grid, and coprime to any prior
value at horizontal and vertical distance at most one. -/
def allowed (s : Array ℕ) (v : ℕ) : Bool :=
  let (x, y) := cell s.size
  decide (1 < v) && (List.range s.size).all fun j =>
    let (u, w) := cell j
    let z := s[j]!
    decide (z ≠ v ∧ ((x-u).natAbs ≤ 1 ∧ (y-w).natAbs ≤ 1 → v.Coprime z))

/-- At each turn choose the least admissible value. After any finite prefix,
a prime larger than all previous entries is an admissible candidate. -/
noncomputable def placed : ℕ → Array ℕ
  | 0 => #[]
  | n + 1 =>
    let s := placed n
    s.push (if n < 4 then #[2, 3, 5, 7][n]! else sInf {v : ℕ | allowed s v = true})

theorem main : ∀ m : ℕ, 1 < m → ∃ n : ℕ, m ∈ placed n := by
  sorry

end OMA.S_oeis_a257329
