import Mathlib

namespace OMA.S_mo_211473

/-- The time s denotes the prefix of length 2s. A prefix is balanced when
exactly s of its bits are one. -/
def BalancedAt {N : ℕ} (word : Fin (2 * N) → Bool) (s : ℕ) : Prop :=
  (Finset.univ.filter fun i : Fin (2 * N) => i.val < 2 * s ∧ word i = true).card = s

noncomputable def hitCount (N : ℕ) (times : Finset ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun word : Fin (2 * N) → Bool =>
    ∃ s ∈ times, BalancedAt word s).card

def terminalTimes (N k : ℕ) : Finset ℕ := Finset.Icc (N + 1 - k) N

/-- MathOverflow 211473, the exact-minimum version of the first question.
Among the equally sized samples of even prefix lengths, the terminal sample
minimizes the number of words with a balanced sampled prefix. -/
theorem main :
    ∀ t : ℝ, 0 < t → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      let k := ⌊t * Real.sqrt (N : ℝ)⌋₊
      k ≤ N ∧ ∀ times : Finset ℕ, times ⊆ Finset.Icc 1 N → times.card = k →
        hitCount N (terminalTimes N k) ≤ hitCount N times := by
  sorry

end OMA.S_mo_211473
