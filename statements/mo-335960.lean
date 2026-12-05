import Mathlib

/-!
# A finite identity for the continued fraction for e

Source: https://mathoverflow.net/questions/335960/have-new-conjectures-generated-by-the-ramanujan-machine-been-proven
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

We verify the finite identity in the discussion for the continued
fraction beginning 3 minus 1 over 4 minus 2 over 5 and so on.
The finite tail parameter is at least two. The expression is a
partial exponential sum plus an explicit rational correction.
-/

namespace OMA.S_mo_335960

noncomputable def fraction : ℕ → ℝ → ℝ
  | 0, x => 3-1/x
  | n+1, x => fraction n ((n : ℝ)+4-((n : ℝ)+2)/x)

noncomputable def partialSum (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (m+1), 1/(k.factorial : ℝ)

theorem main : ∀ (n : ℕ) (x : ℝ) (hx : 2 ≤ x),
    fraction n x = partialSum (n+1) +
      1/((n+1).factorial : ℝ) * (x-1)/(((n+1 : ℕ) : ℝ)*x+1-((n+1 : ℕ) : ℝ)) := by
  sorry

end OMA.S_mo_335960
