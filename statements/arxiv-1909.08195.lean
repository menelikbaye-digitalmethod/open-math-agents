import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_1909_08195

abbrev Site := ℤ × ℤ

abbrev Configuration := Site → ℤ

def Periodic (η : Configuration) : Prop :=
  ∃ h : Site, h ≠ 0 ∧ ∀ z, η (z + h) = η z

/-- The summands are integer-valued, with possibly infinite ranges. -/
def HasPeriodicDecomposition (η : Configuration) (m : ℕ) : Prop :=
  ∃ parts : Fin m → Configuration, (∀ i, Periodic (parts i)) ∧
    ∀ z : Site, η z = ∑ i, parts i z

def realSite (z : Site) : ℝ × ℝ := (z.1, z.2)

def LatticeConvex (S : Finset Site) : Prop :=
  ∀ z : Site, z ∈ S ↔ realSite z ∈ convexHull ℝ (realSite '' (S : Set Site))

noncomputable def patternCount (η : Configuration) (S : Finset Site) : ℕ :=
  (Set.range (fun u : Site => fun z : S => η (z.val + u))).ncard

/-- Conjecture 1.11 of https://arxiv.org/html/1909.08195. -/
theorem main :
    ∀ η : Configuration, (Set.range η).Finite →
      ∀ m : ℕ, 2 ≤ m → HasPeriodicDecomposition η m →
        (∀ j : ℕ, 0 < j → j < m → ¬ HasPeriodicDecomposition η j) →
        ∀ S : Finset Site, S.Nonempty → LatticeConvex S → S.card < patternCount η S := by
  sorry

end OMA.S_arxiv_1909_08195
