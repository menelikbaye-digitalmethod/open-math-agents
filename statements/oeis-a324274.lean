import Mathlib.Data.List.Basic
import Mathlib.Data.Finset.Basic

/-!
# OEIS A324274: Infinite greedy pawn walks

Sources: https://oeis.org/A324274 and https://oeis.org/A324273
The upper-left square is (0,0), and coordinates are (column,row).
Among unvisited squares of opposite label parity, the walk chooses the
least label at the prescribed orthogonal distance.
-/

namespace OMA.S_oeis_a324274

abbrev Square := ℕ × ℕ

def label (p : Square) : ℕ :=
  let diagonal := p.1 + p.2
  diagonal * (diagonal + 1) / 2 + p.2 + 1

/-- Directions in increasing order of the destination label. -/
def destinations (p : Square) : List Square :=
  let step := 1 + label p % 2
  (if step ≤ p.2 then [(p.1, p.2 - step)] else []) ++
  (if step ≤ p.1 then [(p.1 - step, p.2)] else []) ++
  [(p.1 + step, p.2), (p.1, p.2 + step)]

abbrev State := Square × Finset Square

def advance (state : State) : Option State :=
  ((destinations state.1).find? fun q =>
    decide (label q % 2 ≠ label state.1 % 2 ∧ q ∉ state.2)).map
      fun q => (q, insert q state.2)

def run (p : Square) : ℕ → Option State
  | 0 => some (p, {p})
  | n + 1 => (run p n).bind advance

def squareAt (p : Square) (n : ℕ) : Option Square := (run p n).map Prod.fst

def Infinite (p : Square) : Prop := ∀ n, (squareAt p n).isSome

theorem main : Infinite (1, 0) ∧
    ∀ p : Square, Infinite p →
      ∃ t : ℕ, squareAt p t = some (1, 0) ∧
        (∀ n < t, ∀ x : ℕ, squareAt p n ≠ some (x, 0)) ∧
        ∀ n, squareAt p (t + n) = squareAt (1, 0) n := by
  sorry

end OMA.S_oeis_a324274
