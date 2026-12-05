import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Data.Nat.Choose.Basic

/-!
# Integral involving Laguerre polynomial

Source: https://mathoverflow.net/questions/83889
Credit: @yhay81

The question asks for closed forms of integrals `I_n(α, β) = ∫ L_n(x^2 + β^2) e^{-x^2/2 + iαx} dx`
with `L_n` the Laguerre polynomials. The first comment proposes to use the generating function
`∑_{n ≥ 0} L_n(x) z^n = (z - 1)^{-1} exp(-x z / (z - 1))`, from which it derives a closed form
for the generating function of the integrals ("if I calculated (and TeXed) correctly").

The generating function identity of the comment is stated here, for real `x` and `|z| < 1`,
with the Laguerre polynomials `L_n(x) = ∑_{k=0}^{n} binom(n, k) (-1)^k x^k / k!` (so
`L_0 = 1`, `L_1(x) = 1 - x`).

Not stated here: the comment's closed form for the generating function of the integrals
`I_n`, and the question itself.
-/

namespace OMA.S_mo_83889

/-- The Laguerre polynomial `L_n(x) = ∑_{k ≤ n} binom(n, k) (-1)^k x^k / k!`. -/
noncomputable def L (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (-1) ^ k * x ^ k / (k.factorial : ℝ)

/-- The comment's generating function `∑ L_n(x) z^n = (z - 1)^{-1} exp(-x z / (z - 1))`. -/
theorem main :
    ∀ x z : ℝ, |z| < 1 →
      HasSum (fun n => L n x * z ^ n) ((z - 1)⁻¹ * Real.exp (-(x * z) / (z - 1))) := by
  sorry

end OMA.S_mo_83889
