import Mathlib

/-!
# Injective choice function when there are 'only few small sets'

Source: https://mathoverflow.net/questions/277294/injective-choice-function-when-there-are-only-few-small-sets
Credit: @xor2k

The question (MathOverflow 277294) reads, in the parts that pose the claim:
  Let κ be an infinite cardinal and let S be a collection of non-empty subsets of κ such that
  |S| = κ. A map f : S → κ is said to be a choice function if f(S) ∈ S for all S ∈ S.
  This post is about injective choice functions. For the existence of an injective choice
  function, it is easy to see that Hall's condition is necessary:
    For any subset T ⊆ S we have |T| ≤ |⋃T|.
  However, this condition is not sufficient: [...]
  For any infinite cardinal κ and any collection S of non-empty subsets of κ such that |S| = κ
  we set S_{<κ} = {S ∈ S : |S| < κ}.
  Question. If Hall's condition holds for S and |S_{<κ}| < κ, does S have an injective choice
  function?

What is stated: `main` is the yes-answer for every infinite cardinal κ, as the question asks it.

Reading choices:
* The infinite cardinal κ is the cardinality of an infinite type `α` (in `Type`), and subsets of
  κ are subsets of `α`; this changes nothing, since the question only uses the cardinality of κ.
* Hall's condition is required for all subfamilies T of S, with cardinalities of sets as
  Mathlib cardinals (`Cardinal.mk`).

Where it is settled: the page had no answers in the MathOverflow data dump of April 2024; later
answers and edits were not seen.
-/

namespace OMA.S_mo_277294

/-- If S is a family of κ many nonempty subsets of an infinite set of cardinality κ that
satisfies Hall's condition and has fewer than κ members of cardinality less than κ, then S has
an injective choice function. -/
theorem main : ∀ (α : Type) [Infinite α] (S : Set (Set α)),
    (∀ s ∈ S, s.Nonempty) →
    Cardinal.mk S = Cardinal.mk α →
    (∀ T ⊆ S, Cardinal.mk T ≤ Cardinal.mk (⋃₀ T)) →
    Cardinal.mk {s ∈ S | Cardinal.mk s < Cardinal.mk α} < Cardinal.mk α →
    ∃ f : S → α, (∀ s : S, f s ∈ (s : Set α)) ∧ Function.Injective f := by
  sorry

end OMA.S_mo_277294
