import OMAStatements.S_oeis_a183712

namespace OMA.R_oeis_a183712_R1

open OMA.S_oeis_a183712
open Filter Topology

/-- The growth-rate cubic has a greatest real root. -/
def H1 : Prop := ∃ k : ℝ, IsGreatest {x : ℝ | x ^ 3 - 3 * x ^ 2 - x + 1 = 0} k

/-- The limiting-coefficient cubic has a greatest real root. -/
def H2 : Prop := ∃ c : ℝ, IsGreatest {x : ℝ | 148 * x ^ 3 - 296 * x ^ 2 + 90 * x - 1 = 0} c

/-- The normalized sequence converges to the limiting coefficient determined by those roots. -/
def H3 : Prop :=
  ∀ k c : ℝ,
    IsGreatest {x : ℝ | x ^ 3 - 3 * x ^ 2 - x + 1 = 0} k →
    IsGreatest {x : ℝ | 148 * x ^ 3 - 296 * x ^ 2 + 90 * x - 1 = 0} c →
    Tendsto (fun n : ℕ => (a n : ℝ) / k ^ n) atTop (𝓝 c)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a183712.main := by
  intro h1 h2 h3
  obtain ⟨k, hk⟩ := h1
  obtain ⟨c, hc⟩ := h2
  exact ⟨k, c, hk, hc, h3 k c hk hc⟩

end OMA.R_oeis_a183712_R1
