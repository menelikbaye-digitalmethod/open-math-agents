import OMAStatements.S_oeis_a118738

-- Reduction oeis-a118738.R1 of A118738: Number of ones in binary expansion of 5^n.
-- Credit: @hafidh561
--
-- The conjecture is a two-sided statement about the normalised binary weight:
-- `a(n)/n` is eventually at most `log_4(5) + eps` for every `eps > 0` (upper side),
-- and eventually at least `log_4(5) - eps` for every `eps > 0` (lower side).
-- The two halves are logically independent and need different arguments (an upper
-- bound on the number of ones versus a lower bound on it), so each is its own step.

namespace OMA.R_oeis_a118738_R1

open Filter Topology

/-- Upper side: for every `eps > 0`, `a(n)/n <= log_4(5) + eps` eventually. -/
def H1 : Prop :=
  ∀ eps : ℝ, 0 < eps →
    ∀ᶠ n : ℕ in atTop,
      (OMA.S_oeis_a118738.a n : ℝ) / n ≤ Real.logb 4 5 + eps

/-- Lower side: for every `eps > 0`, `a(n)/n >= log_4(5) - eps` eventually. -/
def H2 : Prop :=
  ∀ eps : ℝ, 0 < eps →
    ∀ᶠ n : ℕ in atTop,
      Real.logb 4 5 - eps ≤ (OMA.S_oeis_a118738.a n : ℝ) / n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a118738.main := by
  intro h1 h2
  rw [Metric.tendsto_atTop]
  intro eps heps
  have heps2 : 0 < eps / 2 := by linarith
  rcases (eventually_atTop.1 (h1 (eps / 2) heps2)) with ⟨N1, hN1⟩
  rcases (eventually_atTop.1 (h2 (eps / 2) heps2)) with ⟨N2, hN2⟩
  refine ⟨max N1 N2, ?_⟩
  intro n hn
  have hn1 := hN1 n (le_trans (le_max_left N1 N2) hn)
  have hn2 := hN2 n (le_trans (le_max_right N1 N2) hn)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end OMA.R_oeis_a118738_R1
