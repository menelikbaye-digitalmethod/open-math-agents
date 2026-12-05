import Mathlib

namespace OMA.S_arxiv_2301_01137

def ContainsCopy {m n : ℕ} (F : SimpleGraph (Fin m)) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ f : Fin m ↪ Fin n, ∀ i j, F.Adj i j → G.Adj (f i) (f j)

def ContainsBergeCopy {m n : ℕ} (F : SimpleGraph (Fin m)) (H : Finset (Finset (Fin n))) : Prop :=
  ∃ f : Fin m ↪ Fin n, ∃ φ : F.edgeSet ↪ {s : Finset (Fin n) // s ∈ H},
    ∀ e : F.edgeSet, ∀ v ∈ (e.val : Sym2 (Fin m)), f v ∈ (φ e).val

noncomputable def bergeExtremal {m : ℕ} (F : SimpleGraph (Fin m)) (k n : ℕ) : ℕ :=
  sSup {t | ∃ H : Finset (Finset (Fin n)), (∀ e ∈ H, e.card = k) ∧
    ¬ ContainsBergeCopy F H ∧ t = H.card}

open Classical in
noncomputable def cliqueExtremal {m : ℕ} (F : SimpleGraph (Fin m)) (k n : ℕ) : ℕ :=
  sSup {t | ∃ G : SimpleGraph (Fin n), ¬ ContainsCopy F G ∧ t = (G.cliqueFinset k).card}

/-- Conjecture 1.2 of https://arxiv.org/abs/2301.01137. -/
theorem main :
    ∀ (m : ℕ) (F : SimpleGraph (Fin m)) (k : ℕ), 3 ≤ k →
      (k : ℕ∞) < F.chromaticNumber →
        ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → bergeExtremal F k n = cliqueExtremal F k n := by
  sorry

end OMA.S_arxiv_2301_01137
