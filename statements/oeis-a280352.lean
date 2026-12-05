import Mathlib

/-!
# The consecutive-term ratio conjecture for OEIS A280352

Source: OEIS A280352, https://oeis.org/A280352.
This is the first conjecture about consecutive terms. The sequence
counts compositions into a triangular number of parts. The sum uses
Borysowicz's binomial formula, with zero binomial terms outside the
support. The Lean index `n` corresponds to the OEIS index `n+1`.
-/

namespace OMA.S_oeis_a280352

open Finset Filter
open scoped Topology

theorem main :
    let a (n : ℕ) := ∑ k ∈ range (n+1), n.choose (((k+1)*(k+2))/2-1)
    Tendsto (fun n : ℕ => (a (n+1):ℝ)/a n) atTop (𝓝 2) := by
  sorry

end OMA.S_oeis_a280352
