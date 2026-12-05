import Mathlib

namespace OMA.S_arxiv_2005_09719

/-- A finite order ideal is a downward-closed subset. -/
def Downward {P : Type*} [PartialOrder P] (I : Finset P) : Prop :=
  ∀ ⦃a b⦄, a ≤ b → b ∈ I → a ∈ I

/-- Order ideals containing x. -/
noncomputable def Contains {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    (x : P) : Finset (Finset P) := by
  classical
  exact Finset.univ.filter fun I => Downward I ∧ x ∈ I

/-- Order ideals omitting x. -/
noncomputable def Omits {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    (x : P) : Finset (Finset P) := by
  classical
  exact Finset.univ.filter fun I => Downward I ∧ x ∉ I

/-- Membership frequency below one third. -/
def Low {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P] (x : P) : Prop :=
  2 * (Contains x).card < (Omits x).card

/-- Membership frequency above two thirds. -/
def High {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P] (x : P) : Prop :=
  2 * (Omits x).card < (Contains x).card

/-- Lemma 3.9 of Balance Constants for Coxeter Groups (arXiv:2005.09719). -/
theorem main : ∀ (P : Type*) [PartialOrder P] [Fintype P] [DecidableEq P],
    (∀ x : P, Low x ∨ High x) →
    (∀ y : P, Low y → (∀ z < y, ¬ Low z) →
      ∃ a b, a ≠ b ∧ a ⋖ y ∧ b ⋖ y) ∧
    (∀ x : P, High x → (∀ z, x < z → ¬ High z) →
      ∃ a b, a ≠ b ∧ x ⋖ a ∧ x ⋖ b) := by
  sorry

end OMA.S_arxiv_2005_09719
