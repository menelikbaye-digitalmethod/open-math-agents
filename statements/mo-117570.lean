import Mathlib

/-!
# Binary operation on subsets of rings

Source: https://mathoverflow.net/questions/117570
Credit: @JeremyDevs

Question (MathOverflow 117570, 2012). Let `R` be a non-zero commutative ring with identity. It
is well known that the idempotents of `R` form a group under `x * y = x + y - 2xy`. Now let `T`
be the set of all elements `x` with `x^3 = x`. Is there any general binary operation on `T` that
makes `T` a (semi)group?

The answer is yes, for the trivial reason pointed out in the answer at the source: every
nonempty set carries a group structure (transport one along a bijection with a group of the
same cardinality). `main` states that `T` carries a group structure (in particular a semigroup
structure) for every non-zero commutative ring `R`.

Conventions:
* `T` is the subtype `{x : R // x ^ 3 = x}`; a binary operation making `T` a group is rendered
  as `Nonempty (Group T)`. No naturality or polynomial form of the operation is required, as in
  the literal question (the answer at the source also discusses polynomial operations; that
  refinement is not formalized here).
-/

namespace OMA.S_mo_117570

/-- For every non-zero commutative ring `R`, the set `T = {x | x^3 = x}` admits a binary
operation making it a group. -/
theorem main : ∀ (R : Type) [CommRing R] [Nontrivial R],
    Nonempty (Group {x : R // x ^ 3 = x}) := by
  sorry

end OMA.S_mo_117570
