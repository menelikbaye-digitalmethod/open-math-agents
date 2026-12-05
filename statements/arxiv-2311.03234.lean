import Mathlib

namespace OMA.S_arxiv_2311_03234

open scoped BigOperators

/-- A nonnegative height path from zero to zero compatible with the allowed steps. -/
def IsExcursion {S : Finset (Finset ℤ)} {n : ℕ} (w : Fin n → S) : Prop :=
  ∃ h : Fin (n + 1) → ℤ, h 0 = 0 ∧ h (Fin.last n) = 0 ∧
    (∀ i, 0 ≤ h i) ∧ ∀ i, h i.succ - h i.castSucc ∈ (w i).val

/-- The coefficient of length n in the weighted excursion generating function. -/
noncomputable def excursionCoeff {R : Type} [CommSemiring R] {S : Finset (Finset ℤ)}
    (p : S → R) (n : ℕ) : R := by
  classical
  exact ∑ w : Fin n → S, if IsExcursion w then ∏ i, p (w i) else 0

/-- Theorem 6.3 of Élie de Panafieu and Michael Wallner, *Combinatorics of
nondeterministic walks*, arXiv:2311.03234. For a symmetric finite family of nonempty
step sets, the excursion generating function is invariant under simultaneous reflection
of the step weights. The equality is stated coefficient by coefficient. -/
theorem main :
    ∀ (S : Finset (Finset ℤ)), (∀ s ∈ S, s.Nonempty) →
      ∀ (hs : ∀ s ∈ S, s.image Neg.neg ∈ S) (R : Type) [CommSemiring R] (p : S → R) (n : ℕ),
        excursionCoeff p n = excursionCoeff (fun s => p ⟨s.val.image Neg.neg, hs s.val s.property⟩) n := by
  sorry

end OMA.S_arxiv_2311_03234
