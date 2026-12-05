import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Convergence of Synia's floor sum on logarithmically spaced points

Source: Synia, https://mathoverflow.net/questions/277470 (CC BY-SA 3.0).
Use the unrestricted ordered-pair sum in the defining expression for S_n.
The source also displays a restriction to xy ≤ n, but outside that range
only the first floor necessarily vanishes. The unrestricted sum has finite
support for each positive n since the sample points increase to infinity.
-/

namespace OMA.S_mo_277470

noncomputable def point (i : ℕ) : ℝ := (i + 1 : ℝ) * Real.log (i + 2 : ℝ)

noncomputable def term (n : ℕ) (i j : ℕ) : ℝ :=
  let x := point i
  let y := point j
  if i = j then 0 else
    (⌊(n : ℝ) / (x * y)⌋ : ℝ) / n -
    ((⌊(n : ℝ) / x⌋ : ℝ) / n) * ((⌊(n : ℝ) / y⌋ : ℝ) / n)

theorem main : ∃ L : ℝ, Filter.Tendsto
    (fun n : ℕ => ∑' ij : ℕ × ℕ, term n ij.1 ij.2)
    Filter.atTop (nhds L) := by
  sorry

end OMA.S_mo_277470
