import Mathlib

/-!
# Upper bound on the number of aircraft conflicts

Mercedes Pelegrín and Martina Cerulli, *Aircraft Conflict Resolution: A
Benchmark Generator*, Section 3, the maximum conflict bound immediately
following equation (2).
https://arxiv.org/abs/2405.12836

Two distinct aircraft conflict when their rectilinear trajectories violate
the minimum separation in equation (1) at some nonnegative time. If each
aircraft conflicts with at most maxc others, the number of unordered
conflicting pairs is at most n times maxc divided by two.
-/

open scoped Classical

namespace OMA.S_arxiv_2405_12836

def conflictGraph {n d : ℕ} (p v : Fin n → EuclideanSpace ℝ (Fin d))
    (D : ℝ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ ∃ t : ℝ, 0 ≤ t ∧ dist (p i + t • v i) (p j + t • v j) < D
  symm := ⟨by
    rintro i j ⟨hne, t, ht, hdist⟩
    exact ⟨hne.symm, t, ht, by rwa [dist_comm]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem main : ∀ {n d : ℕ}, (d = 2 ∨ d = 3) →
    ∀ (p v : Fin n → EuclideanSpace ℝ (Fin d)) (D : ℝ), 0 < D →
    ∀ (maxc : ℕ), (∀ i, (conflictGraph p v D).degree i ≤ maxc) →
      (conflictGraph p v D).edgeFinset.card ≤ n * maxc / 2 := by
  sorry

end OMA.S_arxiv_2405_12836
