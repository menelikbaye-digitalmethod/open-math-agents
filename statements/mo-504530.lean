import Mathlib.Data.Fin.SuccPred
import Mathlib.Logic.Embedding.Basic
import Mathlib.Order.Fin.Basic

/-!
# An explicit "easily" computable-and-invertible mapping between permutations?

Source: https://mathoverflow.net/questions/504530
Credit: @yhay81

The question describes a card trick: a spectator lays `m = 27` cards from a deck of `n = 52`
face-up in a row; the assistant turns one of them face-down in place; the magician sees the
row (the position of the face-down card and the other 26 cards in order) and names the
face-down card. The question says the trick is feasible, by the bi-regularity of the
bipartite graph between rows and what the magician sees, and asks for an explicit, easily
computable strategy.

Stated here: that the trick is feasible. A row is an injective map `a : Fin 27 ↪ Fin 52`
(card `a j` at position `j`). The assistant chooses a position `i`; the magician sees `i` and
the face-up cards from left to right, `j ↦ a (i.succAbove j)` for `j : Fin 26`, and must
announce `a i`.

Not stated here: the question itself, an explicit and easily computable strategy, and the
general criterion `C(n, m) ≤ (n)_k` for Fitch Cheney's trick.
-/

namespace OMA.S_mo_504530

/-- The 27-card trick with a 52-card deck can be performed. -/
theorem main :
    ∃ (assistant : (Fin 27 ↪ Fin 52) → Fin 27) (magician : Fin 27 → (Fin 26 → Fin 52) → Fin 52),
      ∀ a : Fin 27 ↪ Fin 52,
        magician (assistant a) (fun j => a ((assistant a).succAbove j)) = a (assistant a) := by
  sorry

end OMA.S_mo_504530
