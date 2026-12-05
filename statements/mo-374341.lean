import Mathlib

/-!
# How to define a function that has these specific properties?

Source: https://mathoverflow.net/questions/374341
Credit: @bry789123-star

On vectors `x, y` of `K` nonnegative integers the post defines `x ≻ y` to mean `x ≠ y`
and `x_i > y_i` at the last position `i = max {i : x_i ≠ y_i}` where they differ, and
`x ⪰ y` to mean `x = y` or `x ≻ y` (the reflected lexicographic order).  It then states
that this is a total order.  That statement is what is formalised here: `⪰` is
reflexive, antisymmetric, transitive and total.  The post's actual question (to construct
a real function with five listed properties, strictly increasing for this order) is not
what is stated.
-/

namespace OMA.S_mo_374341

/-- `x ≻ y`: `x ≠ y`, and `x i > y i` at `i = max {j : x j ≠ y j}`. -/
def Succ {K : ℕ} (x y : Fin K → ℕ) : Prop :=
  x ≠ y ∧ ∃ i, IsGreatest {j | x j ≠ y j} i ∧ y i < x i

/-- `x ⪰ y`: either `x = y` or `x ≻ y`. -/
def Succeq {K : ℕ} (x y : Fin K → ℕ) : Prop :=
  x = y ∨ Succ x y

theorem main : ∀ K : ℕ,
    (∀ x : Fin K → ℕ, Succeq x x) ∧
    (∀ x y : Fin K → ℕ, Succeq x y → Succeq y x → x = y) ∧
    (∀ x y z : Fin K → ℕ, Succeq x y → Succeq y z → Succeq x z) ∧
    (∀ x y : Fin K → ℕ, Succeq x y ∨ Succeq y x) := by
  sorry

end OMA.S_mo_374341
