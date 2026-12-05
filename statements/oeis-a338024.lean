import Mathlib

/-!
# OEIS A338024: cyclic Tower of Hanoi with 4 pegs, final peg one step away

Source: https://oeis.org/A338024
Credit: Sudharsan Rajendiran

A338024(n) is the minimal number of moves for the cyclic variant of the Tower of Hanoi with 4 pegs
and `n` disks, moving the tower to the peg one step away. Paul Zimmermann conjectured the recurrence
`a(n) = a(n-1) + a(n-2) + a(n-3) - 2a(n-5)` for `n > 11`, and Stefano Spezia (Oct 2020, after
Zimmermann) the g.f.
`x(1+5x+8x^2+6x^3+8x^4+8x^6-4x^8+4x^9-4x^10)/((1-x)(1+x)(1-x-2x^3))`.
We state both, the g.f. as an identity of formal power series over `ℤ` with the denominator
`(1-x)(1+x)(1-x-2x^3) = 1 - x - x^2 - x^3 + 2x^5` multiplied across. The offset is 1; our
definition gives `a 0 = 0` (zero disks need zero moves), matching the factor `x`.

Conventions: the pegs are `Fin 4` arranged in a cycle, and a disk may only move from peg `p` to
peg `p + 1` (addition in `Fin 4` wraps around). Disks are `Fin n`, with smaller index meaning
smaller disk; a position is `s : Fin n → Fin 4` giving the peg of each disk (on each peg the disks
are necessarily stacked by size). Disk `k` may move from `s k` to `s k + 1` iff no smaller disk is
on either of these two pegs. All disks start on peg `0` and must end on peg `1`.
-/

namespace OMA.S_oeis_a338024

/-- Disk `k` may legally make a cyclic move in position `s`: no smaller disk lies on its current
peg or on the next peg. -/
def Legal {n : ℕ} (s : Fin n → Fin 4) (k : Fin n) : Prop :=
  ∀ j : Fin n, j < k → s j ≠ s k ∧ s j ≠ s k + 1

/-- One legal move takes position `s` to position `t`. -/
def Step {n : ℕ} (s t : Fin n → Fin 4) : Prop :=
  ∃ k : Fin n, Legal s k ∧ t = Function.update s k (s k + 1)

/-- The tower can be moved from peg `0` to peg `1` in exactly `m` legal moves. -/
def Solvable (n m : ℕ) : Prop :=
  ∃ f : Fin (m + 1) → (Fin n → Fin 4), f 0 = (fun _ => 0) ∧ f (Fin.last m) = (fun _ => 1) ∧
    ∀ i : Fin m, Step (f i.castSucc) (f i.succ)

/-- A338024(n): the minimal number of moves to transfer `n` disks to the peg one step away. -/
noncomputable def a (n : ℕ) : ℕ := sInf {m : ℕ | Solvable n m}

open PowerSeries in
theorem main :
    (∀ n : ℕ, 11 < n →
      (a n : ℤ) = a (n - 1) + a (n - 2) + a (n - 3) - 2 * a (n - 5)) ∧
    (PowerSeries.mk fun n => (a n : ℤ)) * ((1 - X) * (1 + X) * (1 - X - 2 * X ^ 3)) =
      X * (1 + 5 * X + 8 * X ^ 2 + 6 * X ^ 3 + 8 * X ^ 4 + 8 * X ^ 6 - 4 * X ^ 8 + 4 * X ^ 9
        - 4 * X ^ 10) := by
  sorry

end OMA.S_oeis_a338024
