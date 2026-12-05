import Mathlib

/-!
# MO 362228: A variant of the capset problem

Source: https://mathoverflow.net/questions/362228
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

Let `p > 2` be a prime of bounded size. Suppose `A ⊆ G = 𝔽_p^n` has only degenerate solutions to
`x + y = 2a`, `x + z = 2b`, `y + z = 2c`, where a solution is degenerate if any two of `x, y, z`
are equal. Is there some `θ = θ(p) < p` such that `|A| ≤ θ^n`? We state the affirmative answer.

Conventions:
* All six variables `x, y, z, a, b, c` range over `A`; `𝔽_p^n` is `Fin n → ZMod p`.
* The post writes `θ^p`; since `p` is fixed and the question is about large `n` (as for capsets,
  where the bound is exponential in the dimension), we read it as `θ^n`.
* `θ` may depend on `p` but not on `n` or `A`; `|A|` is `A.card`.
-/

namespace OMA.S_mo_362228

/-- `A` has only degenerate solutions: there are no `x, y, z, a, b, c ∈ A` with `x, y, z`
pairwise distinct and `x + y = 2a`, `x + z = 2b`, `y + z = 2c`. -/
def OnlyDegenerate (p n : ℕ) (A : Finset (Fin n → ZMod p)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A,
    x + y = 2 • a → x + z = 2 • b → y + z = 2 • c → x = y ∨ x = z ∨ y = z

/-- For every odd prime `p` there is `θ < p` with `|A| ≤ θ^n` for every such `A ⊆ 𝔽_p^n`. -/
theorem main : ∀ p : ℕ, p.Prime → 2 < p → ∃ θ : ℝ, θ < p ∧ ∀ n : ℕ,
    ∀ A : Finset (Fin n → ZMod p), OnlyDegenerate p n A → (A.card : ℝ) ≤ θ ^ n := by
  sorry

end OMA.S_mo_362228
