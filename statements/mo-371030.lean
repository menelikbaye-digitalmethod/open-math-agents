import Mathlib.Data.ENat.Basic

/-!
# Does Q have any interesting provably recursive functions?

Source: https://mathoverflow.net/questions/371030
Credit: @yhay81

The question asks whether Robinson arithmetic `Q` has a provably recursive function that is
`Q`-provably eventually different from every term. In the comments, Emil Jeřábek answers NO
using the model `ℕ ∪ {∞}` of `Q`, a "black-hole" model in which `∞` lies above every element,
itself included.

Stated here is the semantic fact his argument rests on. Take `ℕ∞ = ℕ ∪ {∞}` with zero `0`,
successor `S x = x + 1` (so `S ∞ = ∞`), and Mathlib's addition and multiplication on `ℕ∞`
(`∞` absorbs addition; `0 * ∞ = ∞ * 0 = 0` and `x * ∞ = ∞ * x = ∞` for `x ≠ 0`). Then:

* all seven axioms of `Q` hold:
  `S x ≠ 0`, `S x = S y → x = y`, `x = 0 ∨ ∃ y, x = S y`, `x + 0 = x`,
  `x + S y = S (x + y)`, `x · 0 = 0`, `x · S y = x · y + x`;
* with the order of `Q` given by `x < y :↔ ∃ z, S z + x = y`, every element `a`, including
  `∞` itself, satisfies `a < ∞`.

Not stated here: the question itself, and the step of the comment from this model to the
answer NO (which is about provability of formulas in `Q`).
-/

namespace OMA.S_mo_371030

/-- The successor of the model. -/
def S (x : ℕ∞) : ℕ∞ := x + 1

theorem main :
    ((∀ x : ℕ∞, S x ≠ 0) ∧ (∀ x y : ℕ∞, S x = S y → x = y) ∧
      (∀ x : ℕ∞, x = 0 ∨ ∃ y, x = S y) ∧ (∀ x : ℕ∞, x + 0 = x) ∧
      (∀ x y : ℕ∞, x + S y = S (x + y)) ∧ (∀ x : ℕ∞, x * 0 = 0) ∧
      (∀ x y : ℕ∞, x * S y = x * y + x)) ∧
    ∀ a : ℕ∞, ∃ z : ℕ∞, S z + a = ⊤ := by
  sorry

end OMA.S_mo_371030
