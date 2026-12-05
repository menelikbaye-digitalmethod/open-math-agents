import Mathlib

/-!
# MathOverflow 239503: Number of solutions to $x_1x_2=x_3x_4\bmod n$

Source: https://mathoverflow.net/questions/239503
Credit: @YevhenDiachenko0

For a prime `p` the number of solutions of `x₁x₂ ≡ x₃x₄ (mod p)` in a box
`B = I₁ × I₂ × I₃ × I₄`, `I_i = [a_i, b_i] ∩ ℕ` with `a_i < b_i`, is
`|B|/p + O(√|B| log² p)`. The question asks whether the prime `p` can be replaced by a
composite `n` in this formula. `main` states the formula for composite `n`: there are a constant
`C` and a threshold `n₀` such that for every composite `n ≥ n₀` and every box the count differs
from `|B|/n` by at most `C √|B| (log n)²`. Conventions: a point `(x₁,x₂,x₃,x₄)` is stored as
`((x₁,x₂),(x₃,x₄))`; only boxes inside `[1,n]^4` are quantified over (`1 ≤ a_i < b_i ≤ n`), which
only weakens the claim. The post also wishes for coprimality side conditions and asks about a
heuristic argument; those parts are not formalized.
-/

namespace OMA.S_mo_239503

open Finset

/-- The box `I₁ × I₂ × I₃ × I₄` with `I_i = [a_i, b_i] ∩ ℕ`; a point `(x₁, x₂, x₃, x₄)` is
written `((x₁, x₂), (x₃, x₄))`. -/
def box (a b : Fin 4 → ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (Icc (a 0) (b 0) ×ˢ Icc (a 1) (b 1)) ×ˢ (Icc (a 2) (b 2) ×ˢ Icc (a 3) (b 3))

/-- The solutions of `x₁ x₂ ≡ x₃ x₄ (mod n)` in the box. -/
def sol (n : ℕ) (a b : Fin 4 → ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (box a b).filter (fun x => x.1.1 * x.1.2 ≡ x.2.1 * x.2.2 [MOD n])

theorem main : ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 2 ≤ n → ¬ n.Prime → ∀ a b : Fin 4 → ℕ,
    (∀ i, 1 ≤ a i ∧ a i < b i ∧ b i ≤ n) →
    |((sol n a b).card : ℝ) - ((box a b).card : ℝ) / n|
      ≤ C * Real.sqrt ((box a b).card : ℝ) * (Real.log n) ^ 2 := by
  sorry

end OMA.S_mo_239503
