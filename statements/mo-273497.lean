import Mathlib
/-! # Conformal mapping and its residue
https://mathoverflow.net/questions/273497

Local version: `p` is the preimage of the disk point and `s` is the chosen holomorphic square root. The recursion performs Taylor-series division on the local denominator. The conclusion characterizes the residue by a principal part with analytic remainder.
-/
namespace OMA.S_mo_273497
noncomputable def jet (p : ℂ) (D : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => fun _ => 1
  | k+1 => dslope (fun z => jet p D k z - jet p D k p / D p * D z) p
open Filter Topology
theorem main : ∀ (f s : ℂ → ℂ) (p a w : ℂ) (k : ℕ), AnalyticAt ℂ f p → f p = a → deriv f p ≠ 0 → w ≠ p → AnalyticAt ℂ s p → (∀ᶠ z in 𝓝 p, s z ^ 2 = deriv f z) →
 let D := fun z => dslope f p z ^ (k+1) * s z * (z-w)
 ∃ H : ℂ → ℂ, AnalyticAt ℂ H p ∧ ∀ᶠ z in 𝓝[≠] p,
  1 / ((f z-a)^(k+1)*s z*(z-w)) = (∑ i ∈ Finset.range k, (jet p D i p / D p) / (z-p)^(k+1-i)) + (jet p D k p / D p)/(z-p) + H z := by sorry
end OMA.S_mo_273497
