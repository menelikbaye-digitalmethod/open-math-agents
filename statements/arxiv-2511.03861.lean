import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Topology.Instances.Real.Lemmas

open Filter

namespace OMA.S_arxiv_2511_03861

noncomputable def ternaryFrequency (d : Fin 3) (n : ℕ) : ℝ :=
  let digits := Nat.digits 3 (2 ^ n)
  (digits.count d.val : ℝ) / (digits.length : ℝ)

/-- Conjecture C1 on ternary digits of powers of two. -/
theorem main :
    ∀ d : Fin 3, Tendsto (ternaryFrequency d) atTop (nhds (1 / 3 : ℝ)) := by
  sorry

end OMA.S_arxiv_2511_03861
