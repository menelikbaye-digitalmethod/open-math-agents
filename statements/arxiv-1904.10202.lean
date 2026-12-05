import Mathlib

/-!
# Rich words and uniquely occurring palindromic suffixes

Josef Rukavicka, *Construction Of A Rich Word Containing Given Two
Factors*, Proposition 2.4. https://arxiv.org/abs/1904.10202

A word is rich when it attains the upper bound of length plus one
distinct palindromic factors, including the empty factor. We prove the
upper bound and characterize equality by the existence of a uniquely
occurring palindromic suffix in every nonempty prefix. A suffix of a
nonempty word occurs uniquely precisely when it is absent from the
word with its last letter removed.
-/

namespace OMA.S_arxiv_1904_10202

noncomputable def palFactors {A : Type} [DecidableEq A] (w : List A) : Finset (List A) := by
  classical
  exact w.sublists.toFinset.filter (fun p => p <:+: w ∧ p.reverse = p)

def HasUniquePalSuffix {A : Type} (w : List A) : Prop :=
  ∃ p : List A, p <:+ w ∧ p.reverse = p ∧ ¬ p <:+: w.dropLast

theorem main : ∀ (A : Type) [DecidableEq A], ∀ w : List A,
    (palFactors w).card ≤ w.length + 1 ∧
      ((palFactors w).card = w.length + 1 ↔
        ∀ v : List A, v <+: w → v ≠ [] → HasUniquePalSuffix v) := by
  sorry

end OMA.S_arxiv_1904_10202
