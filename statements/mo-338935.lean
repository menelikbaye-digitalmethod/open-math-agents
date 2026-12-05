import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Polynomials vanishing almost everywhere

Source: https://mathoverflow.net/questions/338935
Credit: @yhay81

For a function `f : 𝔽_p → 𝔽_p` on the prime field, the source states: "Considering the
evaluation map `P ↦ P(x, f(x))` and comparing the dimensions, it is easy to show that there
exists a bivariate polynomial `P` of total degree `d < √(2p)` such that `P(x, f(x)) = 0` for each
`x ∈ 𝔽_p`." That claim is stated here, with `P` required to be nonzero (otherwise it is empty)
and of total degree at most some `d < √(2p)`.

Not stated here: the question itself, which asks when a polynomial of degree about `p^{1/2+ε}`
vanishes at all but exactly one point `(x, f(x))`.
-/

namespace OMA.S_mo_338935

/-- For every prime `p` and every `f : ZMod p → ZMod p` there are `d < √(2p)` and a nonzero
`P ∈ 𝔽_p[X, Y]` of total degree at most `d` with `P(x, f x) = 0` for all `x`. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (f : ZMod p → ZMod p),
      ∃ d : ℕ, (d : ℝ) < Real.sqrt (2 * p) ∧
        ∃ P : MvPolynomial (Fin 2) (ZMod p), P ≠ 0 ∧ P.totalDegree ≤ d ∧
          ∀ x : ZMod p, MvPolynomial.eval ![x, f x] P = 0 := by
  sorry

end OMA.S_mo_338935
