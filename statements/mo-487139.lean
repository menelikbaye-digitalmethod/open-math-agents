import Mathlib.Data.Nat.Log
import Mathlib.Data.List.Basic
import Mathlib.Order.Bounds.Basic

/-!
# Optimal move count in the frog hopping puzzle

Source: https://mathoverflow.net/questions/487139
Credit: @tewald2024

Each frog starts at zero. A single move takes one frog forward by at most the
population at its departure site, counted before the move. The conjectured
greedy count is one more than the minimum external path length for a full
binary tree with n leaves, the explicit value below. The question assumes n
is positive.
-/

namespace OMA.S_mo_487139

abbrev Population := ℕ → ℕ

def pile (position frogs : ℕ) : Population :=
  fun x => if x = position then frogs else 0

def hop (p : Population) (x y : ℕ) : Population :=
  fun j => if j = x then p j - 1 else if j = y then p j + 1 else p j

inductive Plays (finish : ℕ) : Population → List (ℕ × ℕ) → Population → Prop
  | done (p) : Plays finish p [] p
  | step {p q x y rest} (forward : x < y) (within : y ≤ x + p x)
      (onBoard : y ≤ finish)
      (later : Plays finish (hop p x y) rest q) : Plays finish p ((x,y) :: rest) q

def counts (n : ℕ) : Set ℕ :=
  {m | ∃ moves : List (ℕ × ℕ), moves.length = m ∧ Plays n (pile 0 n) moves (pile n n)}

def conjecturedCount (n : ℕ) : ℕ :=
  1 + n * (Nat.clog 2 n + 1) - 2 ^ Nat.clog 2 n

theorem main : ∀ n : ℕ, 0 < n → IsLeast (counts n) (conjecturedCount n) := by
  sorry

end OMA.S_mo_487139
