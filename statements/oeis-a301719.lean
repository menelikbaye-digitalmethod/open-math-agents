import Mathlib

/-!
# Quadratic growth of the partial sums in OEIS A301719

Sources: https://oeis.org/A301719 and https://oeis.org/A301718.
Submitted by @VestigeClub.

A301718 counts shells about the type V2 vertex of the kre net. Its entry
records the exact generating function proved for the coordination sequence
(https://doi.org/10.1515/zkri-2020-0002). Its denominator is
(1-x)(1-x^5), and its numerator has degree six. The first seven shell counts
and the resulting recurrence below specify that same sequence at every
index. A301719 is its inclusive partial sum starting at the shell at index
zero. The asymptotic claim uses the ratio limit at infinity, and the proof
checks the first seven listed partial sums.
-/

namespace OMA.S_oeis_a301719

def shell : ℕ → ℕ
  | 0 => 1
  | 1 => 5
  | 2 => 11
  | 3 => 17
  | 4 => 23
  | 5 => 28
  | 6 => 33
  | n + 7 => shell (n + 6) + shell (n + 2) - shell (n + 1)

def a (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), shell k

open Filter Topology in
theorem main :
    Tendsto (fun n : ℕ => (a n : ℝ) / (14 * (n : ℝ) ^ 2 / 5)) atTop (𝓝 1) := by
  sorry

end OMA.S_oeis_a301719
