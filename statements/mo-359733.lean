import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Data.Fintype.Basic

/-!
# Rings whose finitely-generated modules are co-hopfian

Source: https://mathoverflow.net/questions/359733
Credit: @yhay81

The question concerns rings all of whose finitely generated modules are co-hopfian, and asks
for an example with von Neumann regular center that is not itself von Neumann regular.
A comment (YCor) gives one: let `M` be the monoid `{1, x, y}` with `xy = xx = x`,
`yx = yy = y` and unit `1`, `K` a field and `A = KM`. Then the center of `A` is `K` (so it
is von Neumann regular), and `A` is not von Neumann regular because
`x − y ∉ (x − y) A (x − y) = 0`.

Stated here, for every field `K`, with `A = MonoidAlgebra K M`:

* the center of `A` (as a `K`-subalgebra) is `⊥`, the scalars `K · 1`;
* `(x − y) a (x − y) = 0` for every `a ∈ A`, while `x − y ≠ 0`;
* consequently `A` is not von Neumann regular: not every `a ∈ A` has some `b` with
  `a = a b a`.

Not stated here: that finitely generated `A`-modules are co-hopfian (the comment notes that
`A` is finite-dimensional), and the question in general.
-/

namespace OMA.S_mo_359733

/-- The three elements `1`, `x`, `y` of the comment's monoid. -/
inductive T
  | one
  | x
  | y
  deriving DecidableEq

instance : Fintype T := ⟨{T.one, T.x, T.y}, by intro a; cases a <;> simp⟩

/-- `1` is the unit, and `m n = m` for `m, n ∈ {x, y}`. -/
def T.mul : T → T → T
  | T.one, b => b
  | a, T.one => a
  | a, _ => a

instance : Monoid T where
  mul := T.mul
  one := T.one
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide

theorem main :
    ∀ (K : Type) [Field K],
      Subalgebra.center K (MonoidAlgebra K T) = ⊥ ∧
      (∀ a : MonoidAlgebra K T,
        (MonoidAlgebra.of K T T.x - MonoidAlgebra.of K T T.y) * a *
          (MonoidAlgebra.of K T T.x - MonoidAlgebra.of K T T.y) = 0) ∧
      MonoidAlgebra.of K T T.x - MonoidAlgebra.of K T T.y ≠ 0 ∧
      ¬ ∀ a : MonoidAlgebra K T, ∃ b, a = a * b * a := by
  sorry

end OMA.S_mo_359733
