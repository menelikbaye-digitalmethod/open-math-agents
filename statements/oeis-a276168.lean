import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Permutation

/-!
# Worst first-player margin in Coins in a Row
Source: Peter Kagey, https://oeis.org/A276168 and https://oeis.org/A276163.
Credit: @jatin6

At each move the current player takes either endpoint. A move earns the value
of that coin minus the remaining game's margin for the opponent. Reversing
the remaining row is just a change of orientation. The fuel is the row length
so that the last move leaves the empty game with margin zero.
-/
namespace OMA.S_oeis_a276168

def play : ℕ → List ℕ → ℤ
  | 0, _ => 0
  | k+1, w =>
    let takeEnd := fun (v : List ℕ) => (v.headD 0 : ℤ) - play k v.tail
    max (takeEnd w) (takeEnd w.reverse)

def margin (w : List ℕ) : ℤ := play w.length w

def coins (n : ℕ) : List ℕ := (List.range n).map Nat.succ

def scores (n : ℕ) : Finset ℤ := ((coins n).permutations.map margin).toFinset

def nonemptyScores (n : ℕ) : (scores n).Nonempty :=
  ⟨margin (coins n), by
    simp only [scores,List.mem_toFinset,List.mem_map,List.mem_permutations]
    exact ⟨coins n, List.Perm.refl _, rfl⟩⟩

def worst (n : ℕ) : ℤ := (scores n).min' (nonemptyScores n)
def best (n : ℕ) : ℤ := (scores n).max' (nonemptyScores n)

/-- A067998(n) = n² - 2n. Both assertions of the source use one-based indexing. -/
theorem main : (∀ n : ℕ, 1 ≤ n → worst (2*n-1) = 2*(n:ℤ) - (n:ℤ)^2) ∧
    (∀ n : ℕ, 1 ≤ n → worst n = (n:ℤ) + 1 - best (n+1)) := by
  sorry

end OMA.S_oeis_a276168
