import Mathlib

/-! Source: https://mathoverflow.net/questions/13701 -/

namespace OMA.S_mo_13701

/-- An adaptive comparison strategy wins on equality and has one continuation
for each strict answer. The argument q counts previous guesses. -/
def CanWin {α : Type} [DecidableEq α] (value : α → ℕ → ℤ) :
    ℕ → Finset α → ℕ → Prop
  | _, s, 0 => s = ∅
  | q, s, n + 1 => s = ∅ ∨ ∃ g : ℤ,
      CanWin value (q + 1) (s.filter fun p => value p q < g) n ∧
      CanWin value (q + 1) (s.filter fun p => g < value p q) n

/-- An executable minimax recurrence searching only currently possible
evaluation values. The candidate set can incorporate earlier answers. -/
def searchWin {α : Type} [DecidableEq α] (value : α → ℕ → ℤ) :
    ℕ → Finset α → ℕ → Bool
  | _, s, 0 => decide (s = ∅)
  | q, s, n + 1 => if s = ∅ then true else
      ((s.image (fun p => value p q)).sort (· ≤ ·)).any (fun g =>
        searchWin value (q + 1) (s.filter fun p => value p q < g) n &&
        searchWin value (q + 1) (s.filter fun p => g < value p q) n)

/-- For the integer-coefficient polynomial comparison oracle, the first
successful budget of the finite search gives the optimal worst-case number
of guesses. The search starts at the given round, and terminates with a
successful budget at most the number of candidate polynomials. -/
theorem main :
    ∀ (d q n : ℕ) (s : Finset (Fin (d + 1) → ℤ)),
      let value := fun (p : Fin (d + 1) → ℤ) (j : ℕ) =>
        ∑ i : Fin (d + 1), p i * (j : ℤ) ^ (i : ℕ)
      (searchWin value q s n = true ↔ CanWin value q s n) ∧
      searchWin value q s s.card = true := by sorry

end OMA.S_mo_13701
