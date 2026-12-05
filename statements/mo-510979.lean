import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Algebra.Ring.Parity

/-!
# Complete all token collections by swapping

Source: JetfiRex, https://mathoverflow.net/questions/510979
Credit: @OriRune

Starting with one distinct token per box, a trade swaps the tokens in two distinct boxes.
The question is whether the minimum number of trades needed for every box to have held
all tokens is exactly `n.choose 2` for every odd `n ≥ 5`. The source treats `n = 3`
as the known exception, with minimum four.
-/

namespace OMA.S_mo_510979

/-- The token in box `i` after performing the swaps in the first `t` positions. -/
def tokenAt {n : ℕ} (trades : List (Fin n × Fin n)) (t : ℕ) (i : Fin n) : Fin n :=
  ((trades.take t).foldl (fun state p j => state (Equiv.swap p.1 p.2 j)) id) i

/-- Every ordered box/token pair occurs, allowing the initial and the final states. -/
def Complete {n : ℕ} (trades : List (Fin n × Fin n)) : Prop :=
  (∀ p ∈ trades, p.1 ≠ p.2) ∧
    ∀ i j : Fin n, ∃ t : Fin (trades.length + 1), tokenAt trades t.val i = j

theorem main :
    ∀ n : ℕ, Odd n → 5 ≤ n →
      IsLeast {k : ℕ | ∃ trades : List (Fin n × Fin n), trades.length = k ∧ Complete trades}
        (n.choose 2) := by
  sorry

end OMA.S_mo_510979
