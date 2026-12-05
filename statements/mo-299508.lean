import Mathlib

/-!
# Möbius cancellation in every short interval

Source: https://mathoverflow.net/questions/299508
The question by Rodrigo asks about uniform cancellation. Lucia's comment
identifies the conjectural scale as (X^ε) for every fixed (ε > 0).

We use closed intervals with real starting point and length. The endpoints
in the sum range over exactly the natural numbers in that interval.
-/

namespace OMA.S_mo_299508

noncomputable def moebiusSum (x h : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, (ArithmeticFunction.moebius n : ℝ)

theorem main : ∀ ε : ℝ, 0 < ε →
    Filter.Tendsto (fun x : ℝ => moebiusSum x (x ^ ε) / x ^ ε)
      Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mo_299508
