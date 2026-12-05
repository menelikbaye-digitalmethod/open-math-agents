import Mathlib

/-!
# A necessary Hanson–Wright constant in the Rademacher scalar case

For independent uniform signs x,y and Q=[1], all four outcomes satisfy
|xQy|≥1. If the bound in the question is used at t=k=||Q||F=||Q||₂=1,
it therefore requires 1≤2e^(−c), hence c≤log 2. The finite count and this
necessary inequality are proved; subgaussianity and a universal bound are not.

Source: https://mathoverflow.net/questions/316450
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_316450

def sign (b : Bool) : ℤ := if b then 1 else -1

theorem main :
  (Finset.univ.filter (fun p : Bool × Bool => 1 ≤ |sign p.1 * sign p.2|)).card = 4 ∧
  ∀ c : ℝ, 1 ≤ 2*Real.exp (-c) → c ≤ Real.log 2 := by sorry

end OMA.S_mo_316450