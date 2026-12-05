import Mathlib

/-!
# Popular subsets in an intersecting family with a minimality condition

Source: https://mathoverflow.net/questions/74227/popular-subsets-in-an-intersecting-family-with-a-minimality-condition
Credit: @xor2k

The question (MathOverflow 74227) considers families F of sets such that:
  First, each family F is intersecting; that is, for all A_1, A_2 in F, we have that
  A_1 cap A_2 is non-empty. Second, each family is finite, and each set in F is finite as well,
  with the maximum cardinality of sets A in F called the size of F. And third, each F satisfies
  the following minimality condition: if A in F and A' is a proper, non-empty subset of A, then
  the family of sets F cup {A'} setminus {A} is not intersecting.
and asks:
  Is it true that given a family F of size n, there exists a set C, with |C|=k such that
  |{ A in F : C subset A }| >= |F| / n^{o(k)} as n -> infinity? If so, how good a bound can
  one obtain? Would |F| / 100^k work?

What is stated: the concrete candidate of the last sentence, the bound |F| / 100^k, for every
family F with the three properties and every k with 1 <= k <= n, where n is the size of F.
The asymptotic version with n^{o(k)} is not stated (its quantifiers are not fixed by the text),
and neither is the question how good a bound one can obtain.

Conventions:
* The sets live in an arbitrary type `α` with decidable equality; a family is a
  `Finset (Finset α)`, so the family and its sets are finite.
* Intersecting: every two members (also a member with itself) have a common element.
* F cup {A'} setminus {A} is read as `insert A' (F.erase A)`; since A' is a proper subset of A,
  the other order of the two operations gives the same family.
* The size of F is the largest cardinality of a member, `F.sup Finset.card`.
* C subset A is read as `C ⊆ A`, and k ranges over 1 <= k <= n (for k = 0 the bound holds with
  the empty set C, and no set C of k elements is contained in a member for k > n).
* The inequality is between real numbers.
-/

namespace OMA.S_mo_74227

/-- Every two members of the family meet. -/
def IsIntersecting {α : Type} [DecidableEq α] (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty

/-- Replacing a member by a proper nonempty subset of it destroys the intersecting property. -/
def IsMinimal {α : Type} [DecidableEq α] (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ A' : Finset α, A' ⊂ A → A'.Nonempty → ¬ IsIntersecting (insert A' (F.erase A))

/-- The size of the family: the maximal cardinality of a member. -/
def size {α : Type} (F : Finset (Finset α)) : ℕ :=
  F.sup Finset.card

/-- The candidate bound of the question: some k-set lies in at least |F| / 100^k members. -/
theorem main :
    ∀ (α : Type) [DecidableEq α] (F : Finset (Finset α)), IsIntersecting F → IsMinimal F →
      ∀ k : ℕ, 1 ≤ k → k ≤ size F →
        ∃ C : Finset α, C.card = k ∧
          (F.card : ℝ) / 100 ^ k ≤ ((F.filter (fun A => C ⊆ A)).card : ℝ) := by
  sorry

end OMA.S_mo_74227
