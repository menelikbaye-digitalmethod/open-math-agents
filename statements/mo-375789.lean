import Mathlib

/-!
# Volume of double cosets `BwB`

Source: https://mathoverflow.net/questions/375789
Credit: @yhay81

The question asks about a step in Macdonald's proof that `q(w_α w) = q(w_α) q(w)` for the
Iwahori subgroup `B` of a `p`-adic group, where `q(w) = (BwB : B)` is the number of left cosets of
`B` in the double coset `BwB`. The edit of the question remarks that the step needs more than
disjointness: it is not true in general that if `G` is a group, `B` a subgroup and the double
cosets `BxB`, `ByB` are disjoint, then `(BxByB : B) = (BxB : B) (ByB : B)`.

That remark is stated here for finite groups, as the negation of the general claim. A set of the
form `B g B` or `B x B y B` is a union of left cosets of `B`, so its index over `B` is its size
divided by `|B|`, and the claimed identity reads
`|BxByB| * |B| = |BxB| * |ByB|` (with `Nat.card`; products of sets are pointwise products).

Not stated here: Macdonald's identity for Iwahori subgroups, which the question asks to
understand.
-/

namespace OMA.S_mo_375789

open Pointwise

theorem main :
    ¬ ∀ (G : Type) [Group G] [Finite G] (B : Subgroup G) (x y : G),
      Disjoint ((B : Set G) * ({x} : Set G) * (B : Set G))
        ((B : Set G) * ({y} : Set G) * (B : Set G)) →
        Nat.card ↥((B : Set G) * ({x} : Set G) * (B : Set G) * ({y} : Set G) * (B : Set G)) *
            Nat.card B =
          Nat.card ↥((B : Set G) * ({x} : Set G) * (B : Set G)) *
            Nat.card ↥((B : Set G) * ({y} : Set G) * (B : Set G)) := by
  sorry

end OMA.S_mo_375789
