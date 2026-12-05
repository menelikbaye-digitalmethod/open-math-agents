import Mathlib

/-!
# A299640: record lows of the difference sequence of cos n + sin n

Source: https://oeis.org/A299640
Credit: @MattGaiser

Clark Kimberling conjectures that the values of the difference sequence at its successive record
lows converge to -1.356... . The entry defines a as the record indices, and its program evaluates
`d[s]`; we accordingly interpret the conjecture as convergence along these indices. The unqualified
literal reading that the whole oscillatory sequence d converges would be false. Its exact lower
endpoint is `-2 * sqrt (1 - cos 1)`, which gives the displayed decimal approximation. The
companion entry A299639 credits Jonas Karlsson for the analogous upper-record observation.

We use the entry's program convention `d n = f (n+1) - f n`, with initial record index zero; each
subsequent record is the least larger index at which d takes a strictly smaller value. This captures
all record lows in order. The `sInf` convention does not assume the existence of later records.
-/

namespace OMA.S_oeis_a299640

noncomputable def d (n : ℕ) : ℝ :=
  (Real.cos ((n : ℝ) + 1) + Real.sin ((n : ℝ) + 1)) -
    (Real.cos (n : ℝ) + Real.sin (n : ℝ))

noncomputable def a : ℕ → ℕ
  | 0 => 0
  | n + 1 => sInf {m : ℕ | a n < m ∧ d m < d (a n)}

theorem main : Filter.Tendsto (fun n => d (a n)) Filter.atTop
    (nhds (-2 * Real.sqrt (1 - Real.cos 1))) := by
  sorry

end OMA.S_oeis_a299640
