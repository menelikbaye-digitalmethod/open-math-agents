import Mathlib

/-!
# A big class of finite groups

Source: https://mathoverflow.net/questions/384382
Credit: @xor2k

The question (MathOverflow 384382) reads:
  Let C be the class of all finite groups G such that for every factorization |G| = ab there
  exists a subgroup H ≠ G such that |G:H| divides a or b (equivalentely, a or b divides |H|).
  [...] Now, my questions are:
  (1) What is the minimum of sizes of all groups outside C?
  (2) Is the class of all finite simple groups a sub-class of C?
  (3) Does anybody know some other vast sub-classes of C?

What is stated: question (2), as the positive claim that every finite simple group lies in C.
Question (2) is self-standing once the class C is defined; the definition of C is copied from the
post into `InC`.

Reading choices:
* A factorization |G| = ab is any pair of natural numbers a, b with a * b = |G| (so a, b ≥ 1 and
  both divide |G|). The trivial factorizations 1 * |G| and |G| * 1 are included, as written; they
  are harmless for a nontrivial group (take H = 1, of index |G|).
* 'A subgroup H ≠ G' is a proper subgroup, `H ≠ ⊤`; the trivial subgroup is allowed.
* '|G:H| divides a or b' is `H.index ∣ a ∨ H.index ∣ b`. Since |G:H| * |H| = |G| = a * b, this is
  the same as: b divides |H| or a divides |H| (the equivalent form given in the post).
* A finite simple group is a finite group with `IsSimpleGroup` (nontrivial, and the only normal
  subgroups are the trivial one and the whole group); the cyclic groups of prime order are
  included. Groups are taken in `Type` (every finite group has a copy there).

Not stated here: question (1) (the minimal order of a group outside C; it asks for a value, and
the post does not propose one) and question (3) (a request for further sub-classes, not a
precise claim).

Disclosure: the copy of the source page available to us (a dump ending April 2024) contains the
question only, no answers; whether the page has answers, accepted or not, and any later answers
were not available.
-/

namespace OMA.S_mo_384382

/-- The class C of the post: for every factorization |G| = a * b there is a subgroup H ≠ G whose
index |G:H| divides a or divides b. -/
def InC (G : Type) [Group G] : Prop :=
  ∀ a b : ℕ, a * b = Nat.card G → ∃ H : Subgroup G, H ≠ ⊤ ∧ (H.index ∣ a ∨ H.index ∣ b)

/-- Question (2) as a positive claim: every finite simple group belongs to the class C. -/
theorem main : ∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G], InC G := by
  sorry

end OMA.S_mo_384382
