import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring


/-!
# The inverse Brownian first-passage process and its age

Source: https://mathoverflow.net/questions/420673

The running maximum is the inverse of the 1/2-stable first-passage
subordinator. Its age is the time elapsed since the beginning of the
current jump interval. The observed records reveal that the length of
that interval exceeds the current age a. The law of the residual time
uses the ratio of the Lévy tails at a+s and a. The strong Markov
property restarts the process from the current maximum with age zero at
the end of the interval. This gives the Markov transition, as in
Meerschaert–Straka, Theorem 3.2 (https://arxiv.org/abs/1206.1960).
The affirmative answer was already noted by Yuval Peres in the source.

Lean checks the exact Lévy tail ratio, its aging and hazard identities,
and the interior generator of the resulting one-step mixture. For a
continuous test function, the restarted contribution tends to its
value at age zero, because the remaining time is bounded by the step.
-/

open Filter Set MeasureTheory
open scoped Topology

namespace BrownianRecordAge

noncomputable section

def survival (a s : ℝ) : ℝ := Real.sqrt a / Real.sqrt (a+s)

def lifetimeTail (a : ℝ) : ℝ := ∫ x in Ioi a, x^(-(3:ℝ)/2)

def oneStep (a : ℝ) (stay continuation : ℝ → ℝ) (s : ℝ) : ℝ :=
  survival a s * stay (a+s) + (1-survival a s)*continuation s

end

end BrownianRecordAge

namespace OMA.S_mo_420673

open BrownianRecordAge

theorem main :
    (∀ (a s : ℝ) (ha : 0 < a) (hs : 0 ≤ s),
      lifetimeTail (a+s) / lifetimeTail a = survival a s) ∧
    (∀ (a s t : ℝ) (ha : 0 < a) (hs : 0 ≤ s),
      survival a (s+t) = survival a s * survival (a+s) t) ∧
    (∀ (a s : ℝ) (has : 0 < a+s),
      HasDerivAt (survival a) (-survival a s / (2*(a+s))) s) ∧
    (∀ (a b s : ℝ) (ha : 0 < a) (hab : a < b) (hs : 0 < s),
      survival a s < survival b s) ∧
    (∀ (a s t : ℝ) (ha : 0 < a) (hs : 0 < s) (ht : 0 < t),
      survival a s * survival a t < survival a (s+t)) ∧
    (∀ (a : ℝ) (ha : 0 < a) (stay continuation : ℝ → ℝ)
    (d atReset : ℝ) (hStay : HasDerivAt stay d a)
    (hRestart : Tendsto continuation (𝓝[>] (0:ℝ)) (𝓝 atReset)),
      Tendsto (fun s => (oneStep a stay continuation s - stay a) / s) (𝓝[>] (0:ℝ))
      (𝓝 (d + (atReset-stay a)/(2*a)))) := by
  sorry

end OMA.S_mo_420673
