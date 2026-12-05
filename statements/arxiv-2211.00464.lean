import Mathlib

namespace OMA.S_arxiv_2211_00464

def independence {V I R : Type} [Fintype V] [Fintype I] [DecidableEq V]
    [CommSemiring R] (edges : I → Finset V) (z : R) : R :=
  ∑ S : Finset V, if ∀ i, ¬ edges i ⊆ S then z ^ S.card else 0

theorem main : ∀ k : ℕ, 3 ≤ k → ∃ c : ℝ, 0 < c ∧
    ∀ (V I : Type) [Fintype V] [Fintype I] [DecidableEq V]
      (edges : I → Finset V) (d : ℕ), 0 < d →
      (∀ i, (edges i).card = k) →
      (∀ i j, i ≠ j → (edges i ∩ edges j).card ≤ 1) →
      (∀ v, (Finset.univ.filter (fun i => v ∈ edges i)).card ≤ d) →
      ∀ z : ℂ, ‖z‖ ^ (k - 1) * (d : ℝ) ≤ c → independence edges z ≠ 0 := by
  sorry

end OMA.S_arxiv_2211_00464
