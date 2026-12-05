import OMAReductions.R_opg_turans_problem_for_hypergraphs_R1
import Mathlib

/-!
An internal-codegree reduction for the even-order K₅³ Turán bound.
On a balanced partition, an internal edge together with a pair from
the opposite side forces a missing crossing edge. Counting the
incidences proves the original bound if internal codegrees are small.
-/
namespace OMA.R_opg_turans_problem_for_hypergraphs_R1_H2_R2

open Finset

private def lowCodegrees {n : ℕ} (F : Finset (Finset (Fin (2*n))))
    (A : Finset (Fin (2*n))) : Prop :=
  ∀ p ∈ A.powersetCard 2, ((A.powersetCard 3 ∩ F).filter (p ⊆ ·)).card ≤ n/3

/-- The upper bound for hypergraphs with a balanced partition whose internal
pair codegrees are at most one third of the part size. -/
def H1 : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin (2*n)))),
    (∀ e ∈ F, e.card = 3) →
    (∀ K : Finset (Fin (2*n)), K.card = 5 → ¬ K.powersetCard 3 ⊆ F) →
    (∃ A B : Finset (Fin (2*n)), A.card = n ∧ B.card = n ∧ A ∪ B = univ ∧
      Disjoint A B ∧ lowCodegrees F A ∧ lowCodegrees F B) →
    F.card ≤ n^2*(n-1)

/-- The remaining case has a high internal pair codegree on at least
one side of every balanced partition. -/
def H2 : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin (2*n)))),
    (∀ e ∈ F, e.card = 3) →
    (∀ K : Finset (Fin (2*n)), K.card = 5 → ¬ K.powersetCard 3 ⊆ F) →
    (∀ A B : Finset (Fin (2*n)), A.card = n → B.card = n → A ∪ B = univ →
      Disjoint A B →
      (∃ p ∈ A.powersetCard 2, n/3 < ((A.powersetCard 3 ∩ F).filter (p ⊆ ·)).card) ∨
      (∃ p ∈ B.powersetCard 2, n/3 < ((B.powersetCard 3 ∩ F).filter (p ⊆ ·)).card)) →
    F.card ≤ n^2*(n-1)

theorem main : H1 → H2 → OMA.R_opg_turans_problem_for_hypergraphs_R1.H2 := by
  intro h1 h2 n F h3 hfree
  by_cases h : ∃ A B : Finset (Fin (2*n)), A.card = n ∧ B.card = n ∧ A ∪ B = univ ∧
      Disjoint A B ∧ lowCodegrees F A ∧ lowCodegrees F B
  · exact h1 n F h3 hfree h
  apply h2 n F h3 hfree
  intro A B hA hB hcover hdis
  by_contra! hlow
  exact h ⟨A,B,hA,hB,hcover,hdis,hlow.1,hlow.2⟩

end OMA.R_opg_turans_problem_for_hypergraphs_R1_H2_R2
