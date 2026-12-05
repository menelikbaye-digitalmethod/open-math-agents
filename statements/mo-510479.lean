import Mathlib

/-!
# A finite cyclic group acts transitively on a finite semifield

Source: https://mathoverflow.net/questions/510479
Credit: @marcusbuffett

The question: let `G` be a finite cyclic group and `F` a finite semifield of order `|G| + 1`.
Assume that `G` acts on `F`, transitively on `F - {0}`, such that `(x + y)^g = x^g + y^g` for all
`x, y ∈ F` and `g ∈ G`. Is it true that `F` is a finite field?

The source recalls the axioms of a finite semifield `(F, +, ∘)`: `(F, +)` is a group, `∘` is
distributive on both sides, `x ∘ y = 0` implies `x = 0` or `y = 0`, and there is a two-sided
identity `ε`. `SemifieldMul F` records such a multiplication on an additive group `F`. As the source
notes, a finite semifield whose multiplication is associative is a finite field; we read
`F is a finite field` as: the multiplication `∘` is associative and commutative.

`main` states that the answer is yes.
-/

namespace OMA.S_mo_510479

/-- A semifield multiplication on an additive group, with the axioms listed in the source. -/
structure SemifieldMul (F : Type) [AddGroup F] where
  /-- the multiplication `∘` -/
  mul : F → F → F
  /-- the identity `ε` -/
  one : F
  left_distrib : ∀ x y z : F, mul x (y + z) = mul x y + mul x z
  right_distrib : ∀ x y z : F, mul (x + y) z = mul x z + mul y z
  eq_zero_or_eq_zero : ∀ x y : F, mul x y = 0 → x = 0 ∨ y = 0
  mul_one : ∀ x : F, mul x one = x
  one_mul : ∀ x : F, mul one x = x

theorem main :
    ∀ (F : Type) [Fintype F] [AddGroup F] (S : SemifieldMul F)
      (G : Type) [Group G] [Fintype G] [IsCyclic G] [MulAction G F],
      Fintype.card F = Fintype.card G + 1 →
      (∀ (g : G) (x y : F), g • (x + y) = g • x + g • y) →
      (∀ x y : F, x ≠ 0 → y ≠ 0 → ∃ g : G, g • x = y) →
      (∀ x y z : F, S.mul (S.mul x y) z = S.mul x (S.mul y z)) ∧
        ∀ x y : F, S.mul x y = S.mul y x := by
  sorry

end OMA.S_mo_510479
