import Mathlib
open Filter Set
open scoped Topology

namespace OMA.S_mo_401631

/-- The indicator in MathOverflow 401631 can create a genuine volatility
jump even for bounded Lipschitz `b` and uniformly positive constant `σ`:
`b(x)=sin x`, `σ=1` gives value 1 at zero and right limit 1/2. This does not
assert or deny weak existence or uniqueness of the corresponding SDE.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main :
    let v : ℝ → ℝ := fun x => 1/(1 + if 0 < Real.sin x then 1 else 0)
    LipschitzWith 1 Real.sin ∧ (∀ x, |Real.sin x| ≤ 1) ∧ v 0 = 1 ∧
      Tendsto v (𝓝[>] (0:ℝ)) (𝓝 (1/2:ℝ)) ∧ ¬ ContinuousAt v 0 := by
  sorry

end OMA.S_mo_401631