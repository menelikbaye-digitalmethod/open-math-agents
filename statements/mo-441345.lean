import Mathlib

/-!
# Polyadic groups with products of arbitrary finite arity

Source: https://mathoverflow.net/questions/441345

The question asks whether polyadic group multiplication can be defined for arbitrary finite
tuples, and whether every resulting structure comes from a fixed-arity group. The answer
on the source page gives the substitution rule illustrated by `[abc] = [a[bc]]` and says
that ordinary group multiplication determines all the products.

Formalization notes:
* A nonempty list represents a tuple of positive arity. The value at the empty list
  is ignored because the question concerns multiplying factors.
* Associativity means that evaluating a nonempty consecutive block first preserves
  the product. This is the arbitrary-arity substitution law used in the answer.
* Division means unique solvability for the entry in any chosen slot when the other
  entries and the result are fixed. This is the usual polyadic group condition at
  each arity of at least two.
* `main` states that these families of products are precisely the nonempty list products
  of ordinary binary groups.
-/

namespace OMA.S_mo_441345

/-- Associative block substitution and unique division in any slot of a tuple. -/
def HasGroupProducts {G : Type*} (p : List G → G) : Prop :=
  (∀ left block right : List G, block ≠ [] →
    p (left ++ block ++ right) = p (left ++ [p block] ++ right)) ∧
  (∀ (left right : List G) (target : G), left ++ right ≠ [] →
    ∃! x, p (left ++ x :: right) = target)

theorem main : ∀ (G : Type*) [Nonempty G] (p : List G → G),
    HasGroupProducts p ↔ ∃ group : Group G,
      letI : Group G := group
      ∀ xs : List G, xs ≠ [] → p xs = xs.prod := by
  sorry

end OMA.S_mo_441345
