import OMAReductions.R_Erdos1030_erdos_1030_R1_H1_R1
import Mathlib

-- Step Erdos1030.erdos_1030.R1.H1.R1.H1: a nonnegative, eventually almost nonincreasing sequence is
-- Cauchy. Given ε, take K with u m <= u k + ε / 3 for K <= k <= m, let s be the infimum of the tail
-- from K (it exists since u >= 0), and pick N >= K with u N < s + ε / 3. Every later term lies in
-- [s, u N + ε / 3], an interval of length below 2 ε / 3.

namespace OMAStepE1030AlmostMonotone

theorem cauchy_of_almost_noninc (u : ℕ → ℝ) (hu : ∀ k, 0 ≤ u k)
    (h : ∀ δ : ℝ, 0 < δ → ∃ K : ℕ, ∀ k m : ℕ, K ≤ k → k ≤ m → u m ≤ u k + δ) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k m : ℕ, K ≤ k → K ≤ m → |u k - u m| < ε := by
  intro ε hε
  obtain ⟨K₁, hK₁⟩ := h (ε / 3) (by positivity)
  obtain ⟨s, hs⟩ : ∃ s, s = sInf (Set.range fun i : ℕ => u (K₁ + i)) := ⟨_, rfl⟩
  have hne : (Set.range fun i : ℕ => u (K₁ + i)).Nonempty := ⟨u K₁, 0, rfl⟩
  have hbdd : BddBelow (Set.range fun i : ℕ => u (K₁ + i)) :=
    ⟨0, fun _ hi => by obtain ⟨i, rfl⟩ := hi; exact hu _⟩
  have hlow : ∀ m ≥ K₁, s ≤ u m := fun m hm => by
    rw [hs]
    exact csInf_le hbdd ⟨m - K₁, congrArg u (by omega)⟩
  obtain ⟨_, ⟨N₀, rfl⟩, hN⟩ :=
    exists_lt_of_csInf_lt hne (show sInf (Set.range fun i : ℕ => u (K₁ + i)) < s + ε / 3 by
      rw [← hs]
      linarith)
  refine ⟨K₁ + N₀, fun k m hk hm => ?_⟩
  have hk' := hK₁ (K₁ + N₀) k (by omega) hk
  have hm' := hK₁ (K₁ + N₀) m (by omega) hm
  have hk'' := hlow k (by omega)
  have hm'' := hlow m (by omega)
  rw [abs_lt]
  constructor <;> linarith

end OMAStepE1030AlmostMonotone

theorem OMA.solution : OMA.R_Erdos1030_erdos_1030_R1_H1_R1.H1 :=
  fun u hu h => OMAStepE1030AlmostMonotone.cauchy_of_almost_noninc u hu h
