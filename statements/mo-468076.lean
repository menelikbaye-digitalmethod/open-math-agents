import Mathlib

/-!
Source: https://mathoverflow.net/questions/468076

For a strictly increasing `σ : ℕ → ℕ` consider the lacunary power series
`S_σ(x) = ∑ (-1)^n x^{σ(n)}`. The question asks whether every real number in
`[0, 2]` arises as `lim_{x → 1⁻} S_σ(x)` for some `σ`, whether this limit is
always `1/2`, and, if not, whether every rational number in `[0, 2]` arises.

We state the answer: every such limit lies in `[0, 1]` (so the answer to the
first and the third question is no), and the limit `3/10` arises (so the limit
is not always `1/2`).
-/

open Filter Topology

namespace OMA.S_mo_468076

/-- The lacunary alternating series `S_σ(x) = ∑ (-1)^n x^{σ(n)}`. -/
noncomputable def S (σ : ℕ → ℕ) (x : ℝ) : ℝ := ∑' n, (-1 : ℝ) ^ n * x ^ σ n

/-- `c` is the limit of `S_σ(x)` as `x → 1⁻` for some strictly increasing `σ`. -/
def IsLimitValue (c : ℝ) : Prop :=
  ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (S σ) (𝓝[<] 1) (𝓝 c)

theorem main : (∀ c, IsLimitValue c → c ∈ Set.Icc (0 : ℝ) 1) ∧ IsLimitValue (3 / 10) := by
  sorry

end OMA.S_mo_468076
