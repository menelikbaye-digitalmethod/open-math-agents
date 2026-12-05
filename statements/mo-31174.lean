import Mathlib

/-!
# Associative binary operations on natural numbers: there are uncountably many

Source: https://mathoverflow.net/questions/31174
Credit: Elemer E Rosinger

The question asks: Which are all the associative binary operations on natural numbers?
In its body it asserts: It is easy to prove that there are infinitely many such associative
operations. And in fact, uncountably many, as shown in the mentioned paper (arXiv math/0508215).

The open-ended request (describe all of them) is not a mathematical statement. `main` states the
concrete claim made in the question: the set of associative binary operations on the natural
numbers is uncountable, both when the natural numbers start at `0` and when they start at `1`.
A disproof would show that one of these two sets is countable.

Formalization notes:
* A binary operation on a type `α` is a function `op : α → α → α`; it is associative when
  `op (op a b) c = op a (op b c)` for all `a b c`. No other condition is imposed, as in the
  question (which asks what happens if we do not ask any conditions).
* Since the source does not fix whether the natural numbers contain `0`, `main` is the conjunction
  of the claim for `ℕ` (starting at `0`) and for `ℕ+` (starting at `1`).
* Uncountable is expressed as `¬ Set.Countable` of the set of associative operations, inside the
  type `α → α → α`. Uncountable implies infinite, so this also covers the weaker claim.
-/

namespace OMA.S_mo_31174

theorem main :
    ¬ Set.Countable {op : ℕ → ℕ → ℕ | ∀ a b c, op (op a b) c = op a (op b c)} ∧
    ¬ Set.Countable {op : ℕ+ → ℕ+ → ℕ+ | ∀ a b c, op (op a b) c = op a (op b c)} := by
  sorry

end OMA.S_mo_31174
