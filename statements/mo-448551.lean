import Mathlib.Order.Hom.Basic
import Mathlib.Order.WithBot
import Mathlib.Data.Sum.Order
import Mathlib.Data.Rat.Init
import Mathlib.Algebra.Order.Ring.Rat

/-!
# What computable pseudo-ordinals are there with initial segment ω₁^CK (1 + η + 1)?

Source: https://mathoverflow.net/questions/448551
Credit: @yhay81

The question recalls Harrison's theorem that a computable pseudo-ordinal is either well-ordered
or of order type `ω₁^CK (1 + η) + α`, and then says that, as a result, no computable linear
order with an initial segment of type `ω₁^CK (1 + η + 1)` can be without hyperarithmetical
descending chains. Noah Schweber's comments refute this sentence: `1 + η + 1` is isomorphic to
an initial segment of `1 + η`, and in particular `η + 1 + η ≅ η`.

Stated here are these two order-type facts, with `η` the order type of `ℚ`, `1` that of a
one-point order, and `+` the lexicographic (ordered) sum `⊕ₗ`:

* `η + 1 + η ≅ η`: an order isomorphism `(ℚ ⊕ₗ Unit) ⊕ₗ ℚ ≃o ℚ`;
* `1 + η + 1` is isomorphic to an initial segment of `1 + η`: with `1 + η = WithBot ℚ` and
  `1 + η + 1 = WithTop (WithBot ℚ)`, there is an order embedding of the latter into the former
  whose range is a lower set.

Not stated here: the question itself (computable linear orders, paths through `O*`), and the
consequence for Harrison orders.
-/

namespace OMA.S_mo_448551

theorem main :
    Nonempty ((ℚ ⊕ₗ Unit) ⊕ₗ ℚ ≃o ℚ) ∧
      ∃ f : WithTop (WithBot ℚ) ↪o WithBot ℚ, IsLowerSet (Set.range f) := by
  sorry

end OMA.S_mo_448551
