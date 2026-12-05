import Mathlib

namespace OMA.S_arxiv_2602_02642

def selectedSum {n : ℕ} (M : Fin n → Fin n → ℤ) (σ : Equiv.Perm (Fin n)) : ℤ :=
  Finset.univ.sum (fun i : Fin n => M (σ i) i)

def AdmitsLoop {n : ℕ} (M : Fin n → Fin n → ℤ) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ (s : Finset (Fin n)) (j : Fin n → Fin n),
    s.Nonempty ∧
    s.image j = s.image (σ : Fin n → Fin n) ∧
    (∀ i : Fin n, i ∈ s → j i ≠ σ i) ∧
    (∀ i : Fin n, i ∈ s → M (j i) i = M (σ i) i) ∧
    Set.InjOn j (s : Set (Fin n))

theorem main :
    ∀ {n : ℕ} (M : Fin n → Fin n → ℤ) (σ : Equiv.Perm (Fin n)),
      AdmitsLoop M σ →
        ∃ τ : Equiv.Perm (Fin n), τ ≠ σ ∧ selectedSum M τ = selectedSum M σ := by
  sorry

end OMA.S_arxiv_2602_02642
