import Mathlib.Order.Extension.Linear
import Mathlib.Data.Finset.Sort

namespace OMA.S_arxiv_2302_04976

/-- A subset of the type A roots e_i - e_j, closed under addition when the sum is a root. -/
def RootClosed {n : ℕ} (S : Fin n → Fin n → Prop) : Prop :=
  (∀ i, ¬ S i i) ∧ ∀ ⦃i j k⦄, i ≠ k → S i j → S j k → S i k

/-- Lim, Proposition 3.3 in type A. The Weyl group acts by permuting the coordinates. -/
theorem main : ∀ (n : ℕ) (R P : Fin n → Fin n → Prop),
    RootClosed R → RootClosed P →
    (∀ ⦃i j⦄, R i j → ¬ R j i) →
    (∀ ⦃i j⦄, i ≠ j → P i j ∨ P j i) →
    (∀ ⦃i j⦄, R i j → P i j) →
    ∃ w : Equiv.Perm (Fin n),
      (∀ ⦃i j⦄, R i j → w i < w j) ∧
      (∀ ⦃i j⦄, w i < w j → P i j) := by sorry

end OMA.S_arxiv_2302_04976
