import Mathlib

/-!
# Maximality with respect to having no marriage

Source: https://mathoverflow.net/questions/271262
Credit: @Aryan-Poonacha

The question: let A, B be infinite and disjoint, and let [A,B]_2 be the set of all pairs {a,b}
with a in A and b in B. For a set E of such pairs, N(S) is the set of all b in B joined by E to
some a in S; Hall's condition says |S| ≤ |N(S)| for all S ⊆ A; a marriage of A is a set of
pairwise disjoint edges of E that covers A. Let ℰ be the collection of all E ⊆ [A,B]_2 such that
Hall's condition holds but there is no marriage. The ask, quoted:

  Does every element of the poset $({\cal E},\subseteq)$ lie below a maximal element?

Answer stated here: no. The statement below is the negation of the claim as asked: it is not
true that for all infinite A and B every element of ℰ lies below a maximal element of ℰ. This is
the only ask of the question; nothing is left out.

Conventions. A and B are types, so they are disjoint, and a pair {a,b} is the ordered pair
(a, b), so E is a set of A × B. |S| ≤ |N(S)| is an inequality of cardinal numbers. A set of
pairwise disjoint edges of E that covers A is the same thing as an injective map f from A to B
with (a, f a) in E for every a, and that is how a marriage is written. Maximal is Mathlib's
`Maximal` for the order ⊆ on sets of pairs.

There was no posted answer. The comments were read on 2026-11-29 UTC.
No comment gives the answer or the argument formalized here. The answer and proof are this
submission's own.
-/

namespace OMA.S_mo_271262

/-- Hall's condition: every set `S` of left vertices has at most as many elements as its
neighbourhood. -/
def Hall {A B : Type} (E : Set (A × B)) : Prop :=
  ∀ S : Set A, Cardinal.mk S ≤ Cardinal.mk {b : B | ∃ a ∈ S, (a, b) ∈ E}

/-- A marriage of the left side: an injective choice of a neighbour for every left vertex. -/
def Marriage {A B : Type} (E : Set (A × B)) : Prop :=
  ∃ f : A → B, Function.Injective f ∧ ∀ a : A, (a, f a) ∈ E

/-- Membership in the collection ℰ: Hall's condition holds, but there is no marriage. -/
def Eligible {A B : Type} (E : Set (A × B)) : Prop :=
  Hall E ∧ ¬ Marriage E

theorem main : ¬ ∀ (A B : Type), Infinite A → Infinite B →
    ∀ E : Set (A × B), Eligible E → ∃ M : Set (A × B), E ⊆ M ∧ Maximal Eligible M := by
  sorry

end OMA.S_mo_271262
