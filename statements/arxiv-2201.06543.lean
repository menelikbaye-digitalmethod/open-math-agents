import Mathlib

/-!
# Projections of a trace monoid onto free monoids

Markus Lohrey, Florian Stober, and Armin Weiß,
*The Power Word Problem in Graph Products*, Lemma 2.
https://arxiv.org/abs/2201.06543

An independence graph presents a trace monoid by identifying words
related by adjacent swaps of independent letters. Given a finite family
of subsets covering exactly the dependent pairs, project a word onto
each subset by deleting all other letters. Two words represent the
same trace exactly when all of these free-monoid projections agree.
-/

namespace OMA.S_arxiv_2201_06543

inductive Swap {A : Type} (I : SimpleGraph A) : List A → List A → Prop
  | step (pre : List A) (a b : A) (post : List A) (h : I.Adj a b) :
      Swap I (pre ++ a :: b :: post) (pre ++ b :: a :: post)

noncomputable def project {A : Type} (S : Set A) (w : List A) : List A := by
  classical
  exact w.filter (fun a => decide (a ∈ S))

theorem main : ∀ (A : Type) (I : SimpleGraph A) (k : ℕ) (S : Fin k → Set A),
    (∀ a b, ¬ I.Adj a b ↔ ∃ i, a ∈ S i ∧ b ∈ S i) →
    ∀ u v, Relation.EqvGen (Swap I) u v ↔ ∀ i, project (S i) u = project (S i) v := by
  sorry

end OMA.S_arxiv_2201_06543
