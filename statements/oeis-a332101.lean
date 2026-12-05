import Mathlib

/-!
# First power bounded by the sum of its predecessors

Sources: https://oeis.org/A332101 and https://oeis.org/A078607.
The first conjecture gives the minimum by rounding n / log 2.
The second says that the alternative formula involving A078607
agrees with the minimum outside a set of natural density zero.
-/

namespace OMA.S_oeis_a332101

open Filter
open scoped Topology

noncomputable def firstSum (n : ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ^ n ≤ ∑ k ∈ Finset.Ico 1 m, k ^ n}

noncomputable def firstDoubling (n : ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ (m + 1) ^ n < 2 * m ^ n}

noncomputable def exceptions (N : ℕ) : ℕ :=
  ((Finset.Icc 2 N).filter (fun n => firstSum n ≠ firstDoubling n + 2)).card

theorem main :
    (∀ n : ℕ, firstSum n = (⌊(n : ℝ) / Real.log 2 + 1 / 2⌋ : ℤ).toNat + 2) ∧
    Tendsto (fun N : ℕ => (exceptions N : ℝ) / N) atTop (𝓝 0) := by
  sorry

end OMA.S_oeis_a332101
