import Mathlib

namespace OMA.S_mo_391668

theorem main :
    ∀ (d : ℕ)
      (A : Equiv.Perm (Fin (d + 1)) → Set (stdSimplex ℝ (Fin (d + 1)))),
      (∀ (s : Finset (Fin (d + 1))), s.Nonempty →
        ∀ x : stdSimplex ℝ (Fin (d + 1)), (∀ j ∉ s, x.val j = 0) →
          ∃ σ : Equiv.Perm (Fin (d + 1)),
            (∀ i, σ i ∈ s ↔ i.val < s.card) ∧ x ∈ A σ) →
      ∃ (σ : Equiv.Perm (Fin (d + 1))) (x : stdSimplex ℝ (Fin (d + 1))),
        ∀ τ : Equiv.Perm (Fin (d + 1)),
          (∃ k : Fin (d + 1), ∀ i, τ i = σ (i + k)) → x ∈ A τ := by
  sorry

end OMA.S_mo_391668
