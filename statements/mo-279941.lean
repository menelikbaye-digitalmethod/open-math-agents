import Mathlib
/-! # Linear dependence on the Grassmannian
https://mathoverflow.net/questions/279941
-/
namespace OMA.S_mo_279941
open Module
abbrev V (K : Type) (n : ℕ) := Fin n → K
/-- Evaluation on alternating forms, i.e. the Plücker vector in dual coordinates. -/
noncomputable def pl (K : Type) [Field K] {k n : ℕ} {U : Submodule K (V K n)} (b : Basis (Fin k) K U) :
    ((V K n) [⋀^Fin k]→ₗ[K] K) → K := fun f => f (fun j => (b j : V K n))
/-- Some subconfiguration has the following incidence property: a subspace meeting
all but one of its members nontrivially must meet the remaining one as well. -/
theorem main : ∀ (K : Type) [Field K] (k n : ℕ), 2 ≤ k → k < n →
    ∀ (U : Fin (k+1) → Submodule K (V K n)), Function.Injective U →
    ∀ b : (i : Fin (k+1)) → Basis (Fin k) K (U i),
    ¬ LinearIndependent K (fun i => pl K (b i)) →
    ∃ s : Finset (Fin (k+1)), s.Nonempty ∧ ∀ i ∈ s, ∀ W : Submodule K (V K n),
      (∀ j ∈ s, j ≠ i → ¬ Disjoint W (U j)) → ¬ Disjoint W (U i) := by sorry
end OMA.S_mo_279941
