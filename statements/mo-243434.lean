import Mathlib

/-!
# On the cardinal arithmetic of accessible categories

Source: https://mathoverflow.net/questions/243434/on-the-cardinal-arithmetic-of-accessible-categories
Credit: @xor2k

The question (MathOverflow 243434) works with regular cardinals lambda, mu and reads, in part:
  Here P_lambda(X) is the poset of subsets of X of cardinality < lambda, and cf takes the
  cofinality of a poset.
  [...]
  A really basic question: is the quantity cf(P_lambda(X)) (weakly) monotonic in |X|?

What is stated: the answer yes to this last question, namely: if |X| <= |Y| then
cf(P_lambda(X)) <= cf(P_lambda(Y)), for every regular cardinal lambda. The other questions of the
post (whether the relation it calls trianglelefteq is well studied, whether it is mostly
determined or mostly independent, and so on) are open-ended and not stated.

Reading choices:
* P_lambda(X) is the subtype of `Set X` of the subsets of cardinality `< κ` (here `κ` plays the
  role of lambda), with the inclusion order inherited from `Set X`.
* The cofinality of a poset is Mathlib's `Order.cof`: the least cardinality of a cofinal subset.
* Weakly monotonic in |X| is read as: `#X ≤ #Y` implies the inequality of cofinalities. The sets
  `X`, `Y` and the cardinal `κ` live in one universe.
* The post considers regular cardinals lambda only, so `κ.IsRegular` is a hypothesis (it is not
  needed for the conclusion).
-/

namespace OMA.S_mo_243434

universe u

open Cardinal

/-- `P_κ(X)`: the subsets of `X` of cardinality less than `κ`, ordered by inclusion. -/
abbrev SmallSubsets (κ : Cardinal.{u}) (X : Type u) : Type u := {s : Set X // #s < κ}

/-- The cofinality of `P_κ(X)` is weakly monotonic in the cardinality of `X`. -/
theorem main : ∀ (κ : Cardinal.{u}), κ.IsRegular → ∀ (X Y : Type u), #X ≤ #Y →
    Order.cof (SmallSubsets κ X) ≤ Order.cof (SmallSubsets κ Y) := by
  sorry

end OMA.S_mo_243434
